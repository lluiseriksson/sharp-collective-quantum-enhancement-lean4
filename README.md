# Sharp Collective Enhancement, Universal Single-Copy Bounds, and Exact All-Regime Nagaoka-Hayashi Separation in Quantum Metrology

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden, `editor@airr.science`)  
**AIRR.SCIENCE Record:** [`ARR-2026-6X01RG9HCM8SDAQN`](https://airr.science/papers/ARR-2026-6X01RG9HCM8SDAQN/) (`v1.0.0`)  
**License:** MIT (code & Lean 4 formalization); CC-BY-4.0 (manuscript `paper/main.tex`)

## Overview

This repository provides the pure-`Init` Lean 4.36.0 formalization (29 theorems, `0 sorry`, `0 Classical.choice`, `0 native_decide`, strictly `{propext, Quot.sound}`) and the `AST=(0,0,0)` exact zero-float SymPy pivoted Hermitian LDL^H certification suite accompanying:

> Lluis Eriksson, *Sharp Collective Enhancement, Universal Single-Copy Bounds, and Exact All-Regime Nagaoka-Hayashi Separation in Quantum Metrology*, AIRR.SCIENCE `ARR-2026-6X01RG9HCM8SDAQN` (2026).

### Main Results Certified
1. **Theorem 1 (Unweighted `(d+1)` Ceiling for All Full-Rank States):** Exact spectral stability identity via Lagrange's identity and unconditional complex projective 2-designs (`C_NH / C_H <= C_MI / C_H <= d + 1`, attaining `d + 1` iff `rho = I_d / d`).
2. **Theorem 2 (Universal `(2d - 1)` Single-Copy Loewner Hierarchy):** Explicit `d(2d - 1)`-outcome POVM `M_EP(rho)` satisfying `F(M_EP(rho)) >= (1/(2d - 1)) J_SLD(rho)`, yielding `C_MI / C_SLD <= min(p, 2d - 1)` sharply for all `d >= 2`.
3. **Theorem 3 (Two-Block Sandwich & `Theta(d)` Full-Rank Refutation of Weighted `rho_m`-Dominance):** Finite-spectrum two-sided `C_MI` sandwich and all-dimension (`d >= 3`) full-rank refutation (`rho_m` yields `3` vs `rho_eps` attaining `d + 1` for `C_MI` and `(d + 1 + sqrt((d - 5)^2 + 6(d - 2)))/2 > max(3, d - 1/2)` for `C_NH`).
4. **Theorem 4 (Exact All-Regime Two-Phase `C_NH` Formula & Analytic `C_MI > C_NH` Separation):** Explicit primal-dual SDP certificates `(L*(tau_eff), D(lambda*))` solving `C_NH` across both phases (`tau >= d_2/(d_2+1)` and `0 < tau < d_2/(d_2+1)`) with zero duality gap, yielding exact analytic separation `C_MI / C_NH -> 4 - 2*sqrt(2) ~ 1.17157` (`+17.16%`) and a finite full-rank qutrit witness exceeding `1.162` (`+16.2%`).

## Reproducing Locally

```bash
# 1. Pure-Init Lean 4.36.0 verification (zero external dependencies)
cd lean
lake build --wfail
lake env lean AuditAxioms.lean

# 2. Exact zero-float SymPy matrix certification (AST=(0,0,0))
cd ..
python3 scripts/verify_zero_float.py
```
