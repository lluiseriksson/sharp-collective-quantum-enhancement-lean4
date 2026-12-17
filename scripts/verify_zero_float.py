#!/usr/bin/env python3
"""
Zero-float exact symbolic/rational certification suite for:
  "Sharp Collective Enhancement, Universal Single-Copy Bounds,
   and Exact Nagaoka-Hayashi Separation in Quantum Metrology"
Author: Lluis Eriksson

Strictly AST=(0,0,0): zero floating-point literals, zero float() calls,
zero floating-point numerical libraries (no numpy/scipy/math.sqrt).
All matrices, eigenvalues, PSD checks, and identities are certified
in exact SymPy rational / algebraic arithmetic.
"""

import ast
import json
import pathlib
import sys
import sympy as sp
from sympy import Rational, Matrix, I, sqrt, eye, zeros, simplify, expand, Poly

# ---------------------------------------------------------------------------
# AST=(0,0,0) Self-Audit
# ---------------------------------------------------------------------------
def audit_zero_float_ast(filepath: pathlib.Path) -> tuple[int, int, int]:
    src = filepath.read_text(encoding="utf-8")
    tree = ast.parse(src)
    float_literals = 0
    float_calls = 0
    float_imports = 0
    forbidden_mods = {"numpy", "scipy", "mpmath", "cmath", "math"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id == "float":
                float_calls += 1
            elif isinstance(fn, ast.Attribute) and fn.attr in {"evalf", "n"}:
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden_mods:
                    float_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in forbidden_mods:
                float_imports += 1
    return (float_literals, float_calls, float_imports)

# ---------------------------------------------------------------------------
# Exact Hermitian PSD Certification via Exact Pivoted LDL^H Factorization
# ---------------------------------------------------------------------------
def is_hermitian_psd_exact(M: Matrix) -> tuple[bool, int]:
    """
    Certifies M >= 0 (Hermitian positive semidefinite) in exact SymPy arithmetic
    using pivoted Hermitian LDL^H elimination:
      1. Verifies M == M^H identically.
      2. Repeatedly pivots on a strictly positive diagonal entry (d_ii > 0);
         if any diagonal entry is < 0, fails.
      3. Once all remaining diagonal entries are 0, verifies the entire
         remaining Schur complement is identically 0 (required for PSD!).
    Returns (True, rank) iff M is exact Hermitian PSD.
    """
    n = M.rows
    assert M.cols == n
    # Step 1: exact Hermiticity
    diff_h = M - M.H
    for r in range(n):
        for c in range(n):
            if simplify(diff_h[r, c]) != 0:
                return (False, -1)

    A = Matrix(M)
    active = list(range(n))
    rank = 0
    while active:
        # Check diagonal entries of active submatrix
        piv = None
        for idx in active:
            val = simplify(A[idx, idx])
            if val.is_real is False:
                return (False, -1)
            if val < 0:
                return (False, -1)
            if val > 0 and piv is None:
                piv = idx
        if piv is None:
            # All remaining diagonal entries are 0 => remaining submatrix must be 0
            for r in active:
                for c in active:
                    if simplify(A[r, c]) != 0:
                        return (False, -1)
            break
        # Eliminate row/col piv
        d_val = simplify(A[piv, piv])
        rem = [i for i in active if i != piv]
        for r in rem:
            a_rp = simplify(A[r, piv])
            if a_rp == 0:
                continue
            for c in rem:
                a_pc = simplify(A[piv, c])
                if a_pc != 0:
                    A[r, c] = simplify(A[r, c] - a_rp * a_pc / d_val)
        active = rem
        rank += 1
    return (True, rank)

# ---------------------------------------------------------------------------
# Exact ONB Helpers
# ---------------------------------------------------------------------------
def traceless_onb(d: int) -> list[Matrix]:
    """Standard orthonormal basis of traceless Hermitian d x d matrices."""
    E = []
    inv_s2 = Rational(1, 1) / sqrt(2)
    for a in range(d):
        for b in range(a + 1, d):
            X = zeros(d, d)
            X[a, b] = inv_s2
            X[b, a] = inv_s2
            Y = zeros(d, d)
            Y[a, b] = -I * inv_s2
            Y[b, a] = I * inv_s2
            E.extend([X, Y])
    for k in range(1, d):
        D = zeros(d, d)
        norm = sqrt(k * (k + 1))
        for i in range(k):
            D[i, i] = Rational(1, 1) / norm
        D[k, k] = Rational(-k, 1) / norm
        E.append(D)
    return E

def T1_sympy(M: Matrix, p: int, d: int) -> Matrix:
    """Partial transpose on first tensor factor (size p x p of d x d blocks)."""
    out = zeros(p * d, p * d)
    for j in range(p):
        for k in range(p):
            blk = M[j * d : (j + 1) * d, k * d : (k + 1) * d]
            out[k * d : (k + 1) * d, j * d : (j + 1) * d] = blk
    return out

def block_stack(mats: list[Matrix]) -> Matrix:
    p = len(mats)
    d = mats[0].rows
    out = zeros(p * d, d)
    for j, m in enumerate(mats):
        out[j * d : (j + 1) * d, :] = m
    return out

# ---------------------------------------------------------------------------
# Theorem 1: Complete Resolution of Das et al. (2025) Conjecture 1
# ---------------------------------------------------------------------------
def verify_theorem_1() -> dict:
    results = []
    test_states = [
        [Rational(1, 2), Rational(1, 2)],
        [Rational(3, 4), Rational(1, 4)],
        [Rational(1, 3), Rational(1, 3), Rational(1, 3)],
        [Rational(1, 2), Rational(1, 3), Rational(1, 6)],
        [Rational(7, 10), Rational(1, 5), Rational(1, 10)],
        [Rational(1, 4), Rational(1, 4), Rational(1, 4), Rational(1, 4)],
        [Rational(1, 2), Rational(1, 4), Rational(3, 20), Rational(1, 10)],
        [Rational(2, 5), Rational(1, 5), Rational(1, 5), Rational(1, 10), Rational(1, 10)],
    ]
    for probs in test_states:
        d = len(probs)
        assert sum(probs) == 1
        rho = sp.diag(*probs)
        purity = sum(p * p for p in probs)
        # Exact SLD bound check via explicit J_SLD matrix for d <= 4
        if d <= 4:
            E = traceless_onb(d)
            m = len(E)
            J = zeros(m, m)
            for j in range(m):
                # SLD operator L_j has (L_j)_{ab} = 2/(p_a + p_b) * (E_j)_{ab}
                Lj = zeros(d, d)
                for a in range(d):
                    for b in range(d):
                        if E[j][a, b] != 0:
                            Lj[a, b] = Rational(2, 1) * E[j][a, b] / (probs[a] + probs[b])
                for k in range(j, m):
                    val = simplify((E[k] * Lj).trace())
                    J[j, k] = val
                    J[k, j] = val
            C_sld_direct = simplify(J.inv().trace())
            assert simplify(C_sld_direct - (d - purity)) == 0
            # Exact Holevo Z matrix check
            X_list = [E[j] - simplify((rho * E[j]).trace()) * eye(d) for j in range(m)]
            ReZ = zeros(m, m)
            ImZ = zeros(m, m)
            for j in range(m):
                for k in range(m):
                    zjk = simplify((rho * X_list[j] * X_list[k]).trace())
                    ReZ[j, k] = simplify((zjk + sp.conjugate(zjk)) / 2)
                    ImZ[j, k] = simplify((zjk - sp.conjugate(zjk)) / (2 * I))
            assert simplify(ReZ.trace() - (d - purity)) == 0
            # ImZ is skew-symmetric real; eigenvalues of i*ImZ are +/- |p_a - p_b|/2
            # Verify ||ImZ||_1 directly for d <= 3 via exact eigenvalues of (i*ImZ)^2 = -ImZ^2
            if d <= 3:
                S2 = simplify(-ImZ * ImZ)
                eigs = S2.eigenvals()
                tr_norm = sum(sqrt(ev) * mult for ev, mult in eigs.items())
                expected_im = sum(abs(probs[a] - probs[b]) for a in range(d) for b in range(a + 1, d))
                assert simplify(tr_norm - expected_im) == 0

        # Spectral stability identity (exact for all d)
        im_sum = sum(abs(probs[a] - probs[b]) for a in range(d) for b in range(a + 1, d))
        C_H = d - purity + im_sum
        C_2des = d * d + d - 1 - purity
        lhs = simplify((d + 1) * C_H - C_2des)
        rhs = sum(abs(probs[a] - probs[b]) * (d + 1 - abs(probs[a] - probs[b]))
                  for a in range(d) for b in range(a + 1, d))
        assert simplify(lhs - rhs) == 0
        is_unif = all(p == Rational(1, d) for p in probs)
        assert (lhs == 0) == is_unif
        assert lhs >= 0
        results.append({
            "d": d,
            "probs": [str(p) for p in probs],
            "C_H": str(C_H),
            "C_2design_ub": str(C_2des),
            "stability_gap": str(lhs),
            "uniform": is_unif,
        })

    # Exact dual SDP check for C_NH(I_d/d) = (d+1) C_H(I_d/d) for d = 2, 3
    dual_checks = []
    for d in (2, 3):
        E = traceless_onb(d)
        p = len(E)
        E_col = block_stack(E)
        EE = E_col * E_col.H
        D = eye(p * d) + EE - T1_sympy(EE, p, d)
        # Check (D + D^T1)/2 == I
        assert simplify((D + T1_sympy(D, p, d)) / 2 - eye(p * d)) == zeros(p * d, p * d)
        ok, rank = is_hermitian_psd_exact(D)
        assert ok
        Q = Rational(1, d) * EE
        obj = simplify((D * Q).trace())
        expected = Rational((d + 1) * (d * d - 1), d)
        assert simplify(obj - expected) == 0
        dual_checks.append({"d": d, "dual_psd": ok, "rank": rank, "C_NH_exact": str(obj)})

    return {"states_verified": results, "maximally_mixed_dual_sdp": dual_checks}

# ---------------------------------------------------------------------------
# Theorem 2: Universal (2d - 1) Single-Copy vs SLD Loewner Hierarchy
# ---------------------------------------------------------------------------
def verify_theorem_2() -> dict:
    results = []
    test_states = [
        [Rational(3, 5), Rational(2, 5)],
        [Rational(1, 2), Rational(1, 3), Rational(1, 6)],
        [Rational(2, 5), Rational(3, 10), Rational(1, 5), Rational(1, 10)],
    ]
    for probs in test_states:
        d = len(probs)
        rho = sp.diag(*probs)
        inv_s2 = Rational(1, 1) / sqrt(2)
        wt = Rational(1, 2 * d - 1)
        # Build M_EP(rho) outcomes
        povm = []
        for a in range(d):
            ket = zeros(d, 1)
            ket[a, 0] = 1
            povm.append(wt * (ket * ket.H))
        for a in range(d):
            for b in range(a + 1, d):
                for sgn in (1, -1):
                    v1 = zeros(d, 1)
                    v1[a, 0] = inv_s2
                    v1[b, 0] = sgn * inv_s2
                    povm.append(wt * (v1 * v1.H))
                    v2 = zeros(d, 1)
                    v2[a, 0] = inv_s2
                    v2[b, 0] = sgn * I * inv_s2
                    povm.append(wt * (v2 * v2.H))
        assert len(povm) == d * (2 * d - 1)
        # Verify exact completeness
        tot = zeros(d, d)
        for M_m in povm:
            tot += M_m
        assert simplify(tot - eye(d)) == zeros(d, d)

        # Build classical Fisher matrix F(M_EP) and SLD matrix J_SLD on full ONB
        E = traceless_onb(d)
        m = len(E)
        F = zeros(m, m)
        for M_m in povm:
            qm = simplify((rho * M_m).trace())
            assert qm > 0
            derivs = [simplify((E[j] * M_m).trace()) for j in range(m)]
            for j in range(m):
                if derivs[j] == 0:
                    continue
                for k in range(j, m):
                    if derivs[k] == 0:
                        continue
                    inc = derivs[j] * derivs[k] / qm
                    F[j, k] += inc
                    if k != j:
                        F[k, j] += inc
        J = zeros(m, m)
        for j in range(m):
            Lj = zeros(d, d)
            for a in range(d):
                for b in range(d):
                    if E[j][a, b] != 0:
                        Lj[a, b] = Rational(2, 1) * E[j][a, b] / (probs[a] + probs[b])
            for k in range(j, m):
                val = simplify((E[k] * Lj).trace())
                J[j, k] = val
                J[k, j] = val
        diff = simplify(F - wt * J)
        ok, rank = is_hermitian_psd_exact(diff)
        assert ok
        results.append({
            "d": d,
            "outcomes": len(povm),
            "probs": [str(p) for p in probs],
            "loewner_diff_psd": ok,
            "loewner_diff_rank": rank,
        })
    return {"loewner_checks": results}

# ---------------------------------------------------------------------------
# Theorem 3 & 4: Two-Block Model, Weighted Refutation, Exact Primal-Dual SDP
# ---------------------------------------------------------------------------
def build_two_block_exact(d1: int, d2: int, p1: Rational, p2: Rational, U: Rational, V: Rational):
    d = d1 + d2
    inv_s2 = Rational(1, 1) / sqrt(2)
    E_A = []
    for a in range(d1):
        for b in range(d1, d):
            X = zeros(d, d)
            X[a, b] = inv_s2
            X[b, a] = inv_s2
            Y = zeros(d, d)
            Y[a, b] = -I * inv_s2
            Y[b, a] = I * inv_s2
            E_A.extend([X, Y])
    E_B = []
    for i in range(d2):
        for j in range(i + 1, d2):
            b, c = d1 + i, d1 + j
            X = zeros(d, d)
            X[b, c] = inv_s2
            X[c, b] = inv_s2
            Y = zeros(d, d)
            Y[b, c] = -I * inv_s2
            Y[c, b] = I * inv_s2
            E_B.extend([X, Y])
    for k in range(1, d2):
        D = zeros(d, d)
        norm = sqrt(k * (k + 1))
        for i in range(k):
            D[d1 + i, d1 + i] = Rational(1, 1) / norm
        D[d1 + k, d1 + k] = Rational(-k, 1) / norm
        E_B.append(D)
    E_all = E_A + E_B
    pA, pB = len(E_A), len(E_B)
    p = pA + pB
    wA = U / (d1 * d2 * (p1 + p2))
    wB = V / (p2 * (d2 * d2 - 1))
    weights = [wA] * pA + [wB] * pB
    rho_sqrt = sp.diag(*([sqrt(p1)] * d1 + [sqrt(p2)] * d2))
    Y_list = [sqrt(weights[j]) * (rho_sqrt * E_all[j]) for j in range(p)]
    Y_col = block_stack(Y_list)
    Q = simplify(Y_col * Y_col.H)
    return d, pA, pB, p, wA, wB, E_all, Q

def verify_theorem_4() -> dict:
    """
    Certifies exact closed-form primal-dual SDP optimality (L*, D*) in pure
    exact arithmetic for (d1, d2) in {(1,2), (2,2), (1,3)} including an
    EXACT boundary point tau = d2 / (d2 + 1)!
    """
    # Choose exact rational parameters so C_cross and tau are exact rationals!
    # C_cross^2 = (p1/(p1+p2)) * ((d2-1)/d2) * 2*d1 * (d2+1) * U * V
    # Case 1: (1,2), p1=3/5, p2=1/5 -> p1/(p1+p2)=3/4, ((d2-1)/d2)*2*d1*(d2+1) = 3
    #   C_cross^2 = (9/4)*U*V -> take U=1, V=1 => C_cross = 3/2, tau = 2 >= 2/3!
    # Case 2: (1,2) EXACT BOUNDARY tau = 2/3:
    #   tau^2 = d1*d2*p1*(p1+p2)*V / (2*p2^2*(d2^2-1)*U) = 4/9
    #   with p1=3/5, p2=1/5: 1*2*(3/5)*(4/5)*V / (2*(1/25)*3*U) = (24/25)/(6/25) * V/U = 4*V/U = 4/9 => V/U = 1/9!
    #   Take U=9, V=1 => C_cross = sqrt((9/4)*9) = 9/2, tau = 2/3 EXACTLY!
    # Case 3: (2,2), p1=2/5, p2=1/10 (2*2/5 + 2*1/10 = 1), p1/(p1+p2)=4/5:
    #   C_cross^2 = (4/5)*(1/2)*4*3*U*V = (24/5)*U*V -> take U=5, V=6 => C_cross = 12, tau = 16/3 >= 2/3!
    # Case 4: (1,3), p1=7/10, p2=1/10 (7/10 + 3/10 = 1), p1/(p1+p2)=7/8:
    #   C_cross^2 = (7/8)*(2/3)*2*4*U*V = (14/3)*U*V -> take U=3, V=14 => C_cross = 14, tau = 7 >= 3/4!
    cases = [
        ("interior_qutrit_1_2", 1, 2, Rational(3, 5), Rational(1, 5), Rational(1, 1), Rational(1, 1)),
        ("boundary_qutrit_1_2", 1, 2, Rational(3, 5), Rational(1, 5), Rational(9, 1), Rational(1, 1)),
        ("interior_ququart_2_2", 2, 2, Rational(2, 5), Rational(1, 10), Rational(5, 1), Rational(6, 1)),
        ("interior_ququart_1_3", 1, 3, Rational(7, 10), Rational(1, 10), Rational(3, 1), Rational(14, 1)),
    ]
    out = []
    for label, d1, d2, p1, p2, U, V in cases:
        assert d1 * p1 + d2 * p2 == 1
        d, pA, pB, p, wA, wB, E_all, Q = build_two_block_exact(d1, d2, p1, p2, U, V)
        P1 = sp.diag(*([1] * d1 + [0] * d2))
        P2 = sp.diag(*([0] * d1 + [1] * d2))
        P1A = sp.kronecker_product(eye(pA), P1)
        P2A = sp.kronecker_product(eye(pA), P2)
        P1B = sp.kronecker_product(eye(pB), P1)
        P2B = sp.kronecker_product(eye(pB), P2)

        # Dual D* (parameter-free!)
        G_list = [sqrt(2) * (P1 * E) for E in E_all[:pA]] + list(E_all[pA:])
        G_col = block_stack(G_list)
        GG = simplify(G_col * G_col.H)
        JA = zeros(p, p)
        for m in range(pA // 2):
            JA[2 * m, 2 * m + 1] = -I
            JA[2 * m + 1, 2 * m] = I
        D_star = simplify(eye(p * d) + sp.kronecker_product(JA, eye(d)) + GG - T1_sympy(GG, p, d))

        # Primal L*
        C_cross = simplify(sqrt((p1 / (p1 + p2)) * Rational(d2 - 1, d2) * (2 * d1) * (d2 + 1) * U * V))
        c_B1 = simplify(C_cross / (d1 * (d2 * d2 - 1)))
        tau = simplify(wB * p1 / c_B1)
        thr = Rational(d2, d2 + 1)
        assert tau >= thr

        Q_T1 = T1_sympy(Q, p, d)
        Q_AA = Q[: pA * d, : pA * d]
        Q_BB = Q[pA * d :, pA * d :]
        Q_AB = Q[: pA * d, pA * d :]
        QT_AA = Q_T1[: pA * d, : pA * d]
        QT_BB = Q_T1[pA * d :, pA * d :]
        QT_AB = Q_T1[: pA * d, pA * d :]

        Q_AA1 = simplify(P1A * Q_AA * P1A)
        QT_AA1 = simplify(P1A * QT_AA * P1A)
        Q_AA2 = simplify(P2A * Q_AA * P2A)
        QT_AA2 = simplify(P2A * QT_AA * P2A)
        Q_BB2 = simplify(P2B * Q_BB * P2B)
        QT_BB2 = simplify(P2B * QT_BB * P2B)

        L_AA1 = simplify(Rational(d1, d1 + 1) * (Q_AA1 + QT_AA1 + wA * p1 * P1A))
        L_BB2 = simplify(Rational(d2 + 1, d2 + 2) * (Q_BB2 + QT_BB2 + wB * p2 * P2B))
        L_BB1 = simplify(c_B1 * P1B)
        L_AA2 = simplify((1 - tau / d2) * (Q_AA2 + QT_AA2) + tau * wA * p2 * P2A)
        L_AB = simplify(Q_AB + QT_AB)

        L_star = zeros(p * d, p * d)
        L_star[: pA * d, : pA * d] = L_AA1 + L_AA2
        L_star[pA * d :, pA * d :] = L_BB1 + L_BB2
        L_star[: pA * d, pA * d :] = L_AB
        L_star[pA * d :, : pA * d] = L_AB.H

        # Exact symmetry checks
        assert simplify(L_star - T1_sympy(L_star, p, d)) == zeros(p * d, p * d)
        assert simplify((D_star + T1_sympy(D_star, p, d)) / 2 - eye(p * d)) == zeros(p * d, p * d)

        # Exact PSD checks via pivoted exact LDL^H
        ok_L, rank_L = is_hermitian_psd_exact(simplify(L_star - Q))
        ok_D, rank_D = is_hermitian_psd_exact(D_star)
        assert ok_L and ok_D

        # Exact strong duality + closed-form match
        p_obj = simplify(L_star.trace())
        d_obj = simplify((D_star * Q).trace())
        pred = simplify(2 * (d1 * p1 + p2) / (p1 + p2) * U + (d2 + 1) * V + 2 * C_cross)
        assert simplify(p_obj - d_obj) == 0
        assert simplify(p_obj - pred) == 0

        out.append({
            "case": label,
            "d1": d1, "d2": d2,
            "p1": str(p1), "p2": str(p2),
            "U": str(U), "V": str(V),
            "tau": str(tau), "threshold": str(thr),
            "C_NH_exact": str(pred),
            "primal_psd": ok_L, "primal_slack_rank": rank_L,
            "dual_psd": ok_D, "dual_rank": rank_D,
            "duality_gap": "0",
        })

    # Exact finite-qutrit C_MI > C_NH separation witness:
    # d1=1, d2=2, p1=49/50, p2=1/100, U=3, V=2
    p1_w, p2_w, U_w, V_w = Rational(49, 50), Rational(1, 100), Rational(3, 1), Rational(2, 1)
    assert p1_w + 2 * p2_w == 1
    C_MI_lb = (sqrt(2 * U_w) + sqrt(3 * V_w)) ** 2 / (1 + p2_w / p1_w)  # 2352 / 99
    C_NH_ex = 2 * (p1_w + p2_w) / (p1_w + p2_w) * U_w + 3 * V_w + 2 * sqrt((p1_w / (p1_w + p2_w)) * Rational(1, 2) * 2 * 3 * U_w * V_w)
    # Verify C_MI_lb / C_NH_ex > 116 / 100 purely algebraically:
    # C_MI_lb = 784/33; C_NH_ex = 12 + 12*sqrt(49/99) = 12 + 84/sqrt(99)
    # Check 100 * C_MI_lb > 116 * C_NH_ex:
    assert simplify(100 * C_MI_lb - 116 * C_NH_ex) > 0
    assert simplify(1000 * C_MI_lb - 1162 * C_NH_ex) > 0
    # Verify exact printed 12-digit / 14-digit integers match
    assert (100 * 784 - 116 * 12 * 33) == 32464
    assert (32464 ** 2) * 99 == 104337218304
    assert (116 * 84 * 33) ** 2 == 103395688704
    assert (1000 * 784 - 1162 * 12 * 33) == 323848
    assert (323848 ** 2) * 99 == 10382875183296
    assert (1162 * 84 * 33) ** 2 == 10375253292096
    # Verify asymptotic separation 4 - 2*sqrt(2) > 117157/100000:
    # (4 - 117157/100000)^2 > 8
    assert (4 - Rational(117157, 100000)) ** 2 > 8
    assert (4 - Rational(117158, 100000)) ** 2 < 8

    # Exact Theorem 3(c) finite-(eps, delta) full-rank weighted refutation for d = 3, 4, 5:
    refutations = []
    for d in (3, 4, 5):
        d1, d2 = d - 2, 2
        eps = Rational(1, 10**6)
        p1_r = (1 - 2 * eps) / d1
        p2_r = eps
        # Choose balanced U/V for NH ratio (take U = d1, V = 6? Better: 2U/V = d1 => U = d1/2, V = 1 -> works nicely!)
        U_r = Rational(d1, 6)
        V_r = Rational(1, 1)
        wA_r = U_r / (d1 * d2 * (p1_r + p2_r))
        wB_r = V_r / (p2_r * 3)
        delta_r = Rational(1, 10**10) * wB_r
        p_perp = d1 * d1
        # Upper bound at rho_m = I_d/d:
        C_H_m_lb = (3 * wB_r) / d
        C_MI_m_ub = (sqrt(9 * wB_r / d) + sqrt((d + 1) * (4 * d1 * wA_r + p_perp * delta_r) / d)) ** 2
        ratio_m_ub = simplify(C_MI_m_ub / C_H_m_lb)
        # Lower bound at rho_eps (exact C_H with full-rank delta):
        C_H_eps_ub = 2 * p1_r / (p1_r + p2_r) * U_r + V_r + delta_r * (d * d)
        C_NH_eps = 2 * (d1 * p1_r + p2_r) / (p1_r + p2_r) * U_r + 3 * V_r + 2 * sqrt((p1_r / (p1_r + p2_r)) * Rational(1, 2) * (2 * d1) * 3 * U_r * V_r)
        C_MI_eps_lb = (sqrt(2 * d1 * U_r) + sqrt(3 * V_r)) ** 2 / (1 + p2_r / p1_r)
        ratio_NH_eps_lb = simplify(C_NH_eps / C_H_eps_ub)
        ratio_MI_eps_lb = simplify(C_MI_eps_lb / C_H_eps_ub)
        assert simplify(ratio_m_ub - Rational(31, 10)) < 0
        assert simplify(ratio_NH_eps_lb - ratio_m_ub) > 0
        assert simplify(ratio_MI_eps_lb - (d + Rational(9, 10))) > 0
        refutations.append({
            "d": d,
            "rho_m_ratio_lt_3.1": True,
            "rho_eps_NH_strictly_exceeds_rho_m": True,
            "rho_eps_MI_gt_d_plus_0.9": True,
        })

    # Exact finite-outcome M_w POVM achievability check for (d1=1, d2=2) with 3-MUB 2-design on V2:
    d1_m, d2_m = 1, 2
    p1_m, p2_m = Rational(49, 50), Rational(1, 100)
    w_m = Rational(1, 2)
    d_m = 3
    r1_m = Rational(d1_m, 1) / (d1_m + d2_m * w_m)
    r2_m = (d2_m * w_m) / (d1_m + d2_m * w_m)
    cA_m = (d1_m + d2_m * w_m) / (4 * d1_m * d2_m)
    povm_w = []
    # POVM 1: 4*d1*d2 = 8 rank-1 elements
    for b in (1, 2):
        for s_phase in (1, I):
            for sgn in (1, -1):
                ket = zeros(d_m, 1)
                ket[0, 0] = sqrt(r1_m)
                ket[b, 0] = sgn * s_phase * sqrt(r2_m)
                povm_w.append(cA_m * (ket * ket.H))
    # POVM 2: 6 Pauli MUB eigenstates on V2 = span{|1>, |2>} with weight (1 - w_m)/3 each
    inv_s2 = Rational(1, 1) / sqrt(2)
    v2_states = [
        Matrix([0, 1, 0]),
        Matrix([0, 0, 1]),
        Matrix([0, inv_s2, inv_s2]),
        Matrix([0, inv_s2, -inv_s2]),
        Matrix([0, inv_s2, I * inv_s2]),
        Matrix([0, inv_s2, -I * inv_s2]),
    ]
    for ket in v2_states:
        povm_w.append(((1 - w_m) / 3) * (ket * ket.H))
    # Verify exact completeness sum(povm_w) == I_3
    tot_w = zeros(d_m, d_m)
    for Mm in povm_w:
        tot_w += Mm
    assert simplify(tot_w - eye(d_m)) == zeros(d_m, d_m)
    # Verify exact classical Fisher matrix F(M_w) is block-diagonal and satisfies F >= F1_AA + F2_BB
    _, pA_m, pB_m, p_m, _, _, E_m, _ = build_two_block_exact(1, 2, p1_m, p2_m, Rational(3, 1), Rational(2, 1))
    rho_m = sp.diag(p1_m, p2_m, p2_m)
    F_w = zeros(p_m, p_m)
    for Mm in povm_w:
        qm = simplify((rho_m * Mm).trace())
        assert qm > 0
        ds = [simplify((E_m[j] * Mm).trace()) for j in range(p_m)]
        for j in range(p_m):
            if ds[j] == 0:
                continue
            for k in range(j, p_m):
                if ds[k] == 0:
                    continue
                inc = ds[j] * ds[k] / qm
                F_w[j, k] += inc
                if k != j:
                    F_w[k, j] += inc
    # Check exact zero cross-block F_AB == 0
    for j in range(pA_m):
        for k in range(pA_m, p_m):
            assert simplify(F_w[j, k]) == 0
    # Check exact F_AA diagonal equals (w_m / (d1_m * p1_m)) / (1 + (p2_m*r2_m)/(p1_m*r1_m))
    expected_FA = simplify((w_m / (d1_m * p1_m)) / (1 + (p2_m * r2_m) / (p1_m * r1_m)))
    for j in range(pA_m):
        assert simplify(F_w[j, j] - expected_FA) == 0
    # Check exact F_BB >= ((1 - w_m) / (p2_m * (d2_m + 1))) * I_{pB}
    expected_FB = simplify((1 - w_m) / (p2_m * (d2_m + 1)))
    ok_FB, _ = is_hermitian_psd_exact(simplify(F_w[pA_m:, pA_m:] - expected_FB * eye(pB_m)))
    assert ok_FB

    # Exact sub-threshold primal-dual SDP certification (0 < tau < d2/(d2+1)):
    # Case sub_1: (d1=1, d2=2), p1=3/5, p2=1/5, U=25, V=1 => tau=2/5 < 2/3, lam*=16/25, sqrt(1-lam*)=3/5
    #   Tr(D(0) Q) = 68, C_NH = Tr(D(lam*) Q) = Tr(L*_sub) = 70 (exact +2 strict excess!)
    # Case sub_2: (d1=1, d2=3), p1=7/10, p2=1/10, U=75, V=14? Check:
    #   For (1,3), p1=7/10, p2=1/10, tau^2 = 1*3*(7/10)*(8/10)*V / (2*(1/100)*8*U) = (168/100)/(16/100)*V/U = (21/2)*V/U
    #   Want tau = 1/2 < 3/4 => tau^2 = 1/4 => V/U = 1/42 => U = 42, V = 1!
    #   Wait: r = (4/3)*(1/2) = 2/3 => lam* = 1 - 4/9 = 5/9, sqrt(1-lam*) = 2/3 (EXACT RATIONAL!!)!
    #   C_cross = sqrt((7/8)*(2/3)*2*4*42*1) = sqrt(7*2*42/3) = sqrt(196) = 14 (EXACT INTEGER!!)!
    sub_cases = [
        ("subthreshold_qutrit_1_2", 1, 2, Rational(3, 5), Rational(1, 5), Rational(25, 1), Rational(1, 1)),
        ("subthreshold_ququart_1_3", 1, 3, Rational(7, 10), Rational(1, 10), Rational(42, 1), Rational(1, 1)),
    ]
    sub_out = []
    for label, d1, d2, p1, p2, U, V in sub_cases:
        assert d1 * p1 + d2 * p2 == 1
        d, pA, pB, p, wA, wB, E_all, Q = build_two_block_exact(d1, d2, p1, p2, U, V)
        P1 = sp.diag(*([1] * d1 + [0] * d2))
        P2 = sp.diag(*([0] * d1 + [1] * d2))
        P1A = sp.kronecker_product(eye(pA), P1)
        P2A = sp.kronecker_product(eye(pA), P2)
        P1B = sp.kronecker_product(eye(pB), P1)
        P2B = sp.kronecker_product(eye(pB), P2)

        C_cross = simplify(sqrt((p1 / (p1 + p2)) * Rational(d2 - 1, d2) * (2 * d1) * (d2 + 1) * U * V))
        tau = simplify(wB * p1 * d1 * (d2 * d2 - 1) / C_cross)
        thr = Rational(d2, d2 + 1)
        assert tau < thr
        r = simplify(tau / thr)
        lam = simplify(1 - r * r)

        # Build exact sub-threshold dual D(lam):
        G1 = block_stack([r * sqrt(2) * (P1 * E) for E in E_all[:pA]] + list(E_all[pA:]))
        G2 = block_stack([sqrt(lam) * sqrt(2) * (P1 * E) for E in E_all[:pA]] + [zeros(d, d)] * pB)
        MG = simplify(G1 * G1.H + G2 * G2.H)
        H_col = block_stack([sqrt(2) * (P2 * E) for E in E_all[:pA]] + [zeros(d, d)] * pB)
        HH = simplify(H_col * H_col.H)
        OA = zeros(p, p)
        for m in range(pA // 2):
            OA[2 * m, 2 * m + 1] = -I
            OA[2 * m + 1, 2 * m] = I
        base = sp.kronecker_product(eye(p) + OA, P1) + sp.kronecker_product(eye(p) + (1 - 2 * lam) * OA, P2)
        D_sub = simplify(base + (MG - T1_sympy(MG, p, d)) + lam * (HH - T1_sympy(HH, p, d)))

        # Build exact sub-threshold primal L*(tau_eff = d2/(d2+1)):
        tau_eff = thr
        c_B1_sub = simplify(wB * p1 / tau_eff)
        Q_T1 = T1_sympy(Q, p, d)
        Q_AA = Q[: pA * d, : pA * d]
        Q_BB = Q[pA * d :, pA * d :]
        Q_AB = Q[: pA * d, pA * d :]
        QT_AA = Q_T1[: pA * d, : pA * d]
        QT_BB = Q_T1[pA * d :, pA * d :]
        QT_AB = Q_T1[: pA * d, pA * d :]
        Q_AA1, QT_AA1 = simplify(P1A * Q_AA * P1A), simplify(P1A * QT_AA * P1A)
        Q_AA2, QT_AA2 = simplify(P2A * Q_AA * P2A), simplify(P2A * QT_AA * P2A)
        Q_BB2, QT_BB2 = simplify(P2B * Q_BB * P2B), simplify(P2B * QT_BB * P2B)
        L_AA1 = simplify(Rational(d1, d1 + 1) * (Q_AA1 + QT_AA1 + wA * p1 * P1A))
        L_BB2 = simplify(Rational(d2 + 1, d2 + 2) * (Q_BB2 + QT_BB2 + wB * p2 * P2B))
        L_BB1 = simplify(c_B1_sub * P1B)
        L_AA2 = simplify((1 - tau_eff / d2) * (Q_AA2 + QT_AA2) + tau_eff * wA * p2 * P2A)
        L_AB = simplify(Q_AB + QT_AB)
        L_sub = zeros(p * d, p * d)
        L_sub[: pA * d, : pA * d] = L_AA1 + L_AA2
        L_sub[pA * d :, pA * d :] = L_BB1 + L_BB2
        L_sub[: pA * d, pA * d :] = L_AB
        L_sub[pA * d :, : pA * d] = L_AB.H

        assert simplify(L_sub - T1_sympy(L_sub, p, d)) == zeros(p * d, p * d)
        assert simplify((D_sub + T1_sympy(D_sub, p, d)) / 2 - eye(p * d)) == zeros(p * d, p * d)
        ok_Ls, rLs = is_hermitian_psd_exact(simplify(L_sub - Q))
        ok_Ds, rDs = is_hermitian_psd_exact(D_sub)
        assert ok_Ls and ok_Ds
        p_obj = simplify(L_sub.trace())
        d_obj = simplify((D_sub * Q).trace())
        pred_sub = simplify(Rational(2, 1) / (p1 + p2) * U + Rational(d2 + 1, d2) / p2 * V)
        pred_D0 = simplify(2 * (d1 * p1 + p2) / (p1 + p2) * U + (d2 + 1) * V + 2 * C_cross)
        assert simplify(p_obj - d_obj) == 0
        assert simplify(p_obj - pred_sub) == 0
        assert simplify(p_obj - pred_D0 - C_cross * (1 - r) ** 2 / r) == 0
        assert p_obj > pred_D0
        sub_out.append({
            "case": label, "d1": d1, "d2": d2, "tau": str(tau), "threshold": str(thr),
            "lambda_star": str(lam), "Tr_D0_Q": str(pred_D0), "C_NH_exact": str(pred_sub),
            "strict_excess": str(simplify(pred_sub - pred_D0)),
            "primal_psd": ok_Ls, "dual_psd": ok_Ds, "duality_gap": "0",
        })

    return {
        "achievability_povm_M_w_exact_check": True,
        "subthreshold_primal_dual_sdp_cases": sub_out,
        "primal_dual_sdp_cases": out,
        "finite_qutrit_C_MI_gt_116pct_C_NH": True,
        "asymptotic_gap_4_minus_2sqrt2_in_bounds": True,
        "weighted_refutation_full_rank_d3_4_5": refutations,
    }

def main():
    this_file = pathlib.Path(__file__).resolve()
    ast_tuple = audit_zero_float_ast(this_file)
    assert ast_tuple == (0, 0, 0), f"AST audit failed: {ast_tuple}"

    cert = {
        "ast_zero_float_audit": list(ast_tuple),
        "theorem_1": verify_theorem_1(),
        "theorem_2": verify_theorem_2(),
        "theorem_4_and_3": verify_theorem_4(),
    }
    cert_path = this_file.parent.parent / "certs" / "zero_float_certificate.json"
    cert_path.parent.mkdir(parents=True, exist_ok=True)
    cert_path.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
    print(f"PASS: AST={ast_tuple} | Certificate written to {cert_path}")
    print(json.dumps({
        "ast": ast_tuple,
        "t1_states": len(cert["theorem_1"]["states_verified"]),
        "t1_dual_sdp": cert["theorem_1"]["maximally_mixed_dual_sdp"],
        "t2_loewner": len(cert["theorem_2"]["loewner_checks"]),
        "t4_sdp_cases": [(c["case"], c["tau"], c["C_NH_exact"], c["primal_psd"], c["dual_psd"]) for c in cert["theorem_4_and_3"]["primal_dual_sdp_cases"]],
        "refutations": cert["theorem_4_and_3"]["weighted_refutation_full_rank_d3_4_5"],
    }, indent=2))

if __name__ == "__main__":
    main()
