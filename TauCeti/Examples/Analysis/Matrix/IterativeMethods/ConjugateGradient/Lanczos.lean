/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.ConjugateGradient.Lanczos
public import TauCeti.Examples.Analysis.Matrix.IterativeMethods.ConjugateGradient
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.Matrix.SpectralMeasure.Krylov

/-!
# Checks for conjugate gradients through Lanczos

For `A = diag(1, 2)`, `b = (1, 1)` and `x₀ = 0` the scalar spectral measure `μ` of `A` at the
initial residual `(1, 1)` has the moments `1 + 2ʲ` and two atoms:

* the monic orthogonal polynomial of degree `1` is `X − 3/2`, and the residual `(1/3, -1/3)` of the
  first iterate `(2/3, 2/3)` is `(−3/2)⁻¹ (A − 3/2) (1, 1)`;
* the squared energy norm of the first error is the error `3/2 − 2 / (3/2) = 1/6` of the one-point
  Gauss rule for `t ↦ t⁻¹`, with the weight `2` at the node `3/2`.
-/

public section

open Matrix MeasureTheory Polynomial TauCeti.OrthogonalPolynomials

namespace TauCeti.Examples.ConjugateGradient

/-- The scalar spectral measure of `diag(1, 2)` at `(1, 1)`. -/
noncomputable def specMeasure : Measure ℝ :=
  posDef_diagonal.isHermitian.vectorSpectralMeasure ![1, 1]

/-- The defining equation of `specMeasure`. -/
theorem specMeasure_def :
    specMeasure = posDef_diagonal.isHermitian.vectorSpectralMeasure ![1, 1] := (rfl)

/-- The `j`-th moment of the spectral measure is `1 + 2ʲ`. -/
theorem integral_pow (j : ℕ) : ∫ x, x ^ j ∂specMeasure = 1 + 2 ^ j := by
  have h := posDef_diagonal.isHermitian.integral_pow_vectorSpectralMeasure ![1, 1] j
  simpa [specMeasure, diagonal_pow, mulVec_diagonal, dotProduct, Fin.sum_univ_two] using h

/-- The spectral measure has two atoms. -/
theorem ncard_support_specMeasure : specMeasure.support.ncard = 2 := by
  rw [specMeasure_def, ← IsHermitian.finrank_krylov_card, finrank_krylov_eq_two]

/-- The total mass is `2`. -/
theorem measureReal_univ : specMeasure.real Set.univ = 2 := by
  have h := integral_pow 0
  norm_num at h
  exact h

/-- The mean of the spectral measure is `3/2`. -/
theorem mean_eq : (∫ x, x ∂specMeasure) / specMeasure.real Set.univ = 3 / 2 := by
  have h := integral_pow 1
  simp only [pow_one] at h
  rw [measureReal_univ, h]
  norm_num

/-- The monic orthogonal polynomial of degree `1` is `X − 3/2`. -/
theorem monic_specMeasure_one : monic specMeasure 1 = X - C (3 / 2) := by
  rw [monic_one, mean_eq]

/-- The integral of `t⁻¹` is `3/2`, the squared energy norm of the initial error. -/
theorem integral_inv : ∫ t, t⁻¹ ∂specMeasure = 3 / 2 := by
  have h := posDef_diagonal.energyNorm_sub_inv_mulVec_sq ![1, 1] 0
  rw [mulVec_zero, sub_zero, ← specMeasure_def, inv_mulVec,
    posDef_diagonal.posSemidef.energyNorm_sq] at h
  rw [← h]
  simp [dotProduct, Fin.sum_univ_two, mulVec_diagonal]
  norm_num

/-- The residual of the first iterate is `(−3/2)⁻¹ (A − 3/2) (1, 1)`. -/
theorem residual_one_eq_aeval :
    ![1, 1] - diagonal ![(1 : ℝ), 2] *ᵥ ![2 / 3, 2 / 3] =
      (-(3 / 2) : ℝ)⁻¹ • (aeval (diagonal ![(1 : ℝ), 2]) (X - C (3 / 2) : ℝ[X]) *ᵥ ![1, 1]) := by
  have h := isCGIterate_one.residual_eq_inv_eval_zero_monic_smul posDef_diagonal
    (by rw [mulVec_zero, sub_zero, ← specMeasure_def, ncard_support_specMeasure]; norm_num)
  rw [mulVec_zero, sub_zero, ← specMeasure_def, monic_specMeasure_one] at h
  simpa only [eval_sub, eval_X, eval_C, zero_sub] using h

/-- The squared energy norm of the first error is the error `3/2 − 2 / (3/2) = 1/6` of the one-point
Gauss rule for `t ↦ t⁻¹`. -/
theorem energyNorm_one_sq :
    energyNorm (diagonal ![(1 : ℝ), 2]) (![2 / 3, 2 / 3] - ![1, 1 / 2]) ^ 2 = 1 / 6 := by
  have h := isCGIterate_one.energyNorm_sub_inv_mulVec_sq_eq_integral_sub_sum posDef_diagonal
    (by rw [mulVec_zero, sub_zero, ← specMeasure_def, ncard_support_specMeasure]; norm_num)
  have hint (n : ℕ) : Integrable (fun x : ℝ ↦ x ^ n) specMeasure :=
    posDef_diagonal.isHermitian.integrable_vectorSpectralMeasure _ _
  have hw := sum_christoffelNumber_of_le_encard hint one_pos (n := 1)
    ((Nat.cast_le.2 (by rw [ncard_support_specMeasure]; norm_num)).trans (Set.ncard_le_encard _))
  rw [Fin.sum_univ_one, measureReal_univ] at hw
  rw [mulVec_zero, sub_zero, ← specMeasure_def, integral_inv, Fin.sum_univ_one, hw, zeros_one,
    mean_eq, inv_mulVec] at h
  rw [h]
  norm_num

end TauCeti.Examples.ConjugateGradient
