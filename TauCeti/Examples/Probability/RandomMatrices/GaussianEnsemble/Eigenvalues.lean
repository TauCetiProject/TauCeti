/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Eigenvalues

/-!
# Examples: eigenvalue laws of the GOE and GUE in small sizes

Checks for the ordered eigenvalue laws of `TauCeti.Probability.gueMeasure` and
`TauCeti.Probability.goeMeasure`.

* For `n = 1` the single GUE eigenvalue is a standard Gaussian, and the single GOE eigenvalue is
  a centred Gaussian of variance `2`.
* For `n = 2` and `β = 2` the Gaussian Selberg integral is
  `∫∫ exp (-(x² + y²)) (x - y)² dx dy = π`.
* Without the factor `n!`, the Hermite ensemble on the strictly decreasing chamber has total mass
  `1 / n!`; for `n = 2` this is `1 / 2`.
-/

open MeasureTheory ProbabilityTheory Real selfAdjoint TauCeti.Probability
open scoped ENNReal

/-- For `n = 1` the GUE eigenvalue is a standard Gaussian. -/
example : (gueMeasure 1).map (fun H ↦ orderedEigenvalues H 0) = gaussianReal 0 1 := by
  rw [← Function.comp_def (fun x : Fin 1 → ℝ ↦ x 0), map_comp_orderedEigenvalues_gueMeasure
    (measurable_pi_apply 0) fun σ x ↦ by rw [Subsingleton.elim σ 1, Equiv.Perm.coe_one,
      Function.comp_id], hermiteBetaEnsemble_one_map_eval_zero two_pos]
  norm_num

/-- For `n = 1` the GOE eigenvalue is a centred Gaussian of variance `2`. -/
example : (goeMeasure 1).map (fun H ↦ orderedEigenvalues H 0) = gaussianReal 0 2 := by
  rw [← Function.comp_def (fun x : Fin 1 → ℝ ↦ x 0), map_comp_orderedEigenvalues_goeMeasure
    (measurable_pi_apply 0) fun σ x ↦ by rw [Subsingleton.elim σ 1, Equiv.Perm.coe_one,
      Function.comp_id], hermiteBetaEnsemble_one_map_eval_zero one_pos]
  norm_num

/-- For `n = 2` and `β = 2` the Gaussian Selberg integral is `π`. -/
example : hermiteBetaPartition 2 2 = π := by
  have h2π : √(2 * π) ^ 2 = 2 * π := sq_sqrt (by positivity)
  have h2 : √(2 : ℝ) ^ 4 = 4 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, sq_sqrt zero_le_two]
    norm_num
  calc hermiteBetaPartition 2 2 = 2 * √(2 * π) ^ 2 / √(2 : ℝ) ^ 4 := by
        rw [hermiteBetaPartition_two]
        norm_num [Nat.superFactorial]
    _ = π := by
        rw [h2π, h2]
        ring

/-- Without the factor `n!`, the Hermite ensemble at `β = 2` gives the strictly decreasing
chamber of `ℝ²` mass `1 / 2`. -/
example : hermiteBetaEnsemble 2 2 {x | StrictAnti x} = 2⁻¹ := by
  rw [hermiteBetaEnsemble_setOf_strictAnti two_pos, Nat.factorial_two, Nat.cast_ofNat]
