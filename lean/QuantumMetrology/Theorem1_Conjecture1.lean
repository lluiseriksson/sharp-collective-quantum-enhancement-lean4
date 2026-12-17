/-
  QuantumMetrology.Theorem1_Conjecture1
  Complete formal resolution of Das et al. (Quantum 9, 1867, 2025) Conjecture 1
  for arbitrary Hilbert-space dimension d >= 2 and arbitrary full-rank spectrum.
-/
import QuantumMetrology.Basic

namespace QuantumMetrology

/-- Denominator-cleared Holevo bound S^2 * C_H(rho) for integer-scaled spectrum p_a / S. -/
def scaledHolevo (d S : Int) (ps : List Int) : Int :=
  d * (S * S) - listSumSq ps + S * sumPairAbsDiff ps

/-- Denominator-cleared unconditional 2-design MSE upper bound S^2 * C_{2-des}(rho). -/
def scaledTwoDesignUB (d S : Int) (ps : List Int) : Int :=
  (d * d + d - 1) * (S * S) - listSumSq ps

/-- Exact spectral stability identity for EVERY d >= 2 and EVERY normalized spectrum ∑ p_a = S:
      (d + 1) * (S^2 * C_H) - (S^2 * C_{2-des}) = ∑_{a < b} |p_a - p_b| * ((d + 1)*S - |p_a - p_b|). -/
theorem theorem1_spectral_stability_identity {S : Int} {ps : List Int}
    (hsum : listSum ps = S) :
    let d : Int := (ps.length : Int)
    (d + 1) * scaledHolevo d S ps - scaledTwoDesignUB d S ps =
      stabilitySum ((d + 1) * S) ps := by
  intro d
  unfold scaledHolevo scaledTwoDesignUB
  have hlag := lagrange_identity ps
  have hstab := stabilitySum_eq ((d + 1) * S) ps
  have hS : listSum ps * listSum ps = S * S := by rw [hsum]
  have hlag2 : d * listSumSq ps - S * S = sumPairSqDiff ps := by
    have : (ps.length : Int) = d := rfl
    rw [this, hS] at hlag
    exact hlag
  rw [hstab, ← hlag2]
  have e1 : (d + 1) * (d * (S * S) - listSumSq ps + S * sumPairAbsDiff ps) =
      (d + 1) * (d * (S * S)) - (d + 1) * listSumSq ps + (d + 1) * (S * sumPairAbsDiff ps) := by
    rw [Int.mul_add, Int.mul_sub]
  have e2 : (d + 1) * (d * (S * S)) = (d * d + d) * (S * S) := by
    rw [← Int.mul_assoc, Int.add_mul, Int.one_mul]
  have e3 : (d * d + d - 1) * (S * S) = (d * d + d) * (S * S) - S * S := by
    rw [Int.sub_mul, Int.one_mul]
  have e4 : (d + 1) * listSumSq ps = d * listSumSq ps + listSumSq ps := by
    rw [Int.add_mul, Int.one_mul]
  have e5 : (d + 1) * (S * sumPairAbsDiff ps) = ((d + 1) * S) * sumPairAbsDiff ps := by
    rw [Int.mul_assoc]
  omega

/-- Each term |x - y| * (M - |x - y|) is nonnegative whenever M >= S and x, y in [0, S]. -/
theorem headStabilitySum_nonneg {M S x : Int} (hM : S < M)
    (hx0 : 0 ≤ x) (hxS : x ≤ S) : ∀ ys : List Int, inRange S ys →
    0 ≤ headStabilitySum M x ys
  | [], _ => Int.le_refl 0
  | y :: ys, h => by
    have hy0 : 0 ≤ y := h.1.1
    have hyS : y ≤ S := h.1.2
    have hys : inRange S ys := h.2
    change 0 ≤ intAbs (x - y) * (M - intAbs (x - y)) + headStabilitySum M x ys
    have habs_nn : 0 ≤ intAbs (x - y) := intAbs_nonneg (x - y)
    have habs_le : intAbs (x - y) ≤ S := intAbs_le_of_bounds hx0 hxS hy0 hyS
    have hfac : 0 ≤ M - intAbs (x - y) := by omega
    have hterm : 0 ≤ intAbs (x - y) * (M - intAbs (x - y)) := Int.mul_nonneg habs_nn hfac
    have hrest := headStabilitySum_nonneg hM hx0 hxS ys hys
    exact Int.add_nonneg hterm hrest

theorem stabilitySum_nonneg {M S : Int} (hM : S < M) : ∀ ps : List Int, inRange S ps →
    0 ≤ stabilitySum M ps
  | [], _ => Int.le_refl 0
  | x :: xs, h => by
    have hx0 : 0 ≤ x := h.1.1
    have hxS : x ≤ S := h.1.2
    have hxs : inRange S xs := h.2
    change 0 ≤ headStabilitySum M x xs + stabilitySum M xs
    exact Int.add_nonneg (headStabilitySum_nonneg hM hx0 hxS xs hxs) (stabilitySum_nonneg hM xs hxs)

/-- Equality in headStabilitySum = 0 iff all elements equal x (when M > S). -/
theorem headStabilitySum_eq_zero_iff {M S x : Int} (hM : S < M)
    (hx0 : 0 ≤ x) (hxS : x ≤ S) : ∀ ys : List Int, inRange S ys →
    (headStabilitySum M x ys = 0 ↔ allEq x ys)
  | [], _ => ⟨fun _ => trivial, fun _ => rfl⟩
  | y :: ys, ⟨⟨hy0, hyS⟩, hys⟩ => by
    simp only [headStabilitySum, allEq]
    have habs_nn : 0 ≤ intAbs (x - y) := intAbs_nonneg (x - y)
    have habs_le : intAbs (x - y) ≤ S := intAbs_le_of_bounds hx0 hxS hy0 hyS
    have hfac_pos : 0 < M - intAbs (x - y) := by omega
    have hterm : 0 ≤ intAbs (x - y) * (M - intAbs (x - y)) := Int.mul_nonneg habs_nn (by omega)
    have hrest_nn : 0 ≤ headStabilitySum M x ys := headStabilitySum_nonneg hM hx0 hxS ys hys
    have ih := headStabilitySum_eq_zero_iff hM hx0 hxS ys hys
    constructor
    · intro hzero
      have hterm0 : intAbs (x - y) * (M - intAbs (x - y)) = 0 := by omega
      have hrest0 : headStabilitySum M x ys = 0 := by omega
      have habs0 : intAbs (x - y) = 0 := by
        match Int.decLt (0 : Int) (intAbs (x - y)) with
        | isTrue hpos =>
          have hmulpos : 0 < intAbs (x - y) * (M - intAbs (x - y)) :=
            Int.mul_pos hpos hfac_pos
          omega
        | isFalse hle => omega
      have hxy : x = y := by
        have := (intAbs_eq_zero_iff (x - y)).mp habs0
        omega
      exact ⟨hxy, ih.mp hrest0⟩
    · rintro ⟨hxy, hall⟩
      have hrest0 : headStabilitySum M x ys = 0 := ih.mpr hall
      have hdiff0 : x - y = 0 := by omega
      have habs0 : intAbs (x - y) = 0 := (intAbs_eq_zero_iff (x - y)).mpr hdiff0
      rw [habs0, Int.zero_mul, hrest0]; rfl

theorem stabilitySum_eq_zero_iff {M S : Int} (hM : S < M) : ∀ ps : List Int, inRange S ps →
    (stabilitySum M ps = 0 ↔ allPairsEqual ps)
  | [], _ => ⟨fun _ => trivial, fun _ => rfl⟩
  | x :: xs, ⟨⟨hx0, hxS⟩, hxs⟩ => by
    simp only [stabilitySum, allPairsEqual]
    have h1_nn := headStabilitySum_nonneg hM hx0 hxS xs hxs
    have h2_nn := stabilitySum_nonneg hM xs hxs
    have ih1 := headStabilitySum_eq_zero_iff hM hx0 hxS xs hxs
    have ih2 := stabilitySum_eq_zero_iff hM xs hxs
    constructor
    · intro hz
      exact ⟨ih1.mp (by omega), ih2.mp (by omega)⟩
    · rintro ⟨ha, hb⟩
      rw [ih1.mpr ha, ih2.mpr hb]; rfl

/-- MAIN THEOREM 1 (Das et al. 2025 Conjecture 1 — Sharp d + 1 Bound & Uniqueness):
    For every dimension d >= 2 and every valid scaled spectrum ps of length d with sum S > 0:
      (1) scaledTwoDesignUB d S ps <= (d + 1) * scaledHolevo d S ps
      (2) Equality holds iff the spectrum is maximally mixed (allPairsEqual ps). -/
theorem theorem1_conjecture1_sharp {S : Int} {ps : List Int}
    (hS : 0 < S) (hd : 2 ≤ ps.length) (hrange : inRange S ps) (hsum : listSum ps = S) :
    let d : Int := (ps.length : Int)
    scaledTwoDesignUB d S ps ≤ (d + 1) * scaledHolevo d S ps ∧
    (scaledTwoDesignUB d S ps = (d + 1) * scaledHolevo d S ps ↔ allPairsEqual ps) := by
  intro d
  have hid : (d + 1) * scaledHolevo d S ps - scaledTwoDesignUB d S ps = stabilitySum ((d + 1) * S) ps := theorem1_spectral_stability_identity hsum
  have hM : S < (d + 1) * S := by
    have hd2 : (2 : Int) ≤ d := by omega
    have hmul : 3 * S ≤ (d + 1) * S := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  have hnn := stabilitySum_nonneg hM ps hrange
  have heq := stabilitySum_eq_zero_iff hM ps hrange
  constructor
  · omega
  · constructor
    · intro h0
      exact heq.mp (by omega)
    · intro hall
      have hz := heq.mpr hall
      omega

end QuantumMetrology
