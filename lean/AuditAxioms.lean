import QuantumMetrology

-- Concrete non-vacuous witnesses confirming every hypothesis is genuinely inhabited
example : QuantumMetrology.scaledTwoDesignUB 3 6 [3, 2, 1] ≤
    (3 + 1) * QuantumMetrology.scaledHolevo 3 6 [3, 2, 1] := by
  have h := QuantumMetrology.theorem1_conjecture1_sharp (S := 6) (ps := [3, 2, 1])
    (by omega) (by decide) (by simp [QuantumMetrology.inRange]) (by rfl)
  exact h.1

example : QuantumMetrology.scaledTwoDesignUB 3 3 [1, 1, 1] =
    (3 + 1) * QuantumMetrology.scaledHolevo 3 3 [1, 1, 1] := by
  have h := QuantumMetrology.theorem1_conjecture1_sharp (S := 3) (ps := [1, 1, 1])
    (by omega) (by decide) (by simp [QuantumMetrology.inRange]) (by rfl)
  exact h.2.mpr (by simp [QuantumMetrology.allPairsEqual, QuantumMetrology.allEq])

#print axioms QuantumMetrology.lagrange_identity
#print axioms QuantumMetrology.cauchy_schwarz_two_block
#print axioms QuantumMetrology.theorem1_spectral_stability_identity
#print axioms QuantumMetrology.theorem1_conjecture1_sharp
#print axioms QuantumMetrology.theorem2_povm_completeness_weight
#print axioms QuantumMetrology.theorem2_povm_outcome_count
#print axioms QuantumMetrology.theorem2_loewner_coherence_identity
#print axioms QuantumMetrology.theorem2_loewner_coherence_ge
#print axioms QuantumMetrology.theorem2_beats_full_param_count
#print axioms QuantumMetrology.theorem2_sharpness_two_block
#print axioms QuantumMetrology.theorem3_tradeoff_core_identity
#print axioms QuantumMetrology.theorem3_tradeoff_core_le
#print axioms QuantumMetrology.theorem3_cs_two_term
#print axioms QuantumMetrology.theorem3_refutation_MI_all_d
#print axioms QuantumMetrology.theorem3_refutation_NH_all_d
#print axioms QuantumMetrology.theorem3_NH_linear_growth_identity
#print axioms QuantumMetrology.theorem4_primal_AA1_trace
#print axioms QuantumMetrology.theorem4_primal_BB2_trace
#print axioms QuantumMetrology.theorem4_dual_BB_casimir_trace
#print axioms QuantumMetrology.theorem4_sharp_phase_boundary
#print axioms QuantumMetrology.theorem4_d2_optimality_and_strict_gap
#print axioms QuantumMetrology.theorem4_asymptotic_separation_brackets
#print axioms QuantumMetrology.theorem4_finite_qutrit_separation_gt_116pct
#print axioms QuantumMetrology.theorem4_finite_qutrit_witness_in_regime
#print axioms QuantumMetrology.theorem4_finite_qutrit_separation_gt_1162
#print axioms QuantumMetrology.theorem4_finite_qutrit_116_exact_digits
#print axioms QuantumMetrology.theorem4_subthreshold_excess_pos
#print axioms QuantumMetrology.theorem4_subthreshold_AA2_trace
#print axioms QuantumMetrology.theorem4_balanced_ratio_optimal
