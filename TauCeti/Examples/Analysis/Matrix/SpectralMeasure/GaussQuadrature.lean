/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.Lanczos.GaussQuadrature
import Mathlib.Tactic.NormNum
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Checks for the Gauss rules of a spectral measure

For `A = diag(1, 2, 4)` and `b = (1, 1, 1)` the scalar spectral measure `μ` of `A` at `b` is
`δ₁ + δ₂ + δ₄`, with moments `b* Aʲ b = 1 + 2ʲ + 4ʲ`, that is `3, 7, 21, …`, and grade `3`:

* the Gauss rule with `k ≤ 3` nodes gives the moments of degree less than `2k`;
* the one-point Gauss rule has the weight `3` at the node `7/3`. It is exact in degrees `0` and
  `1`, and gives `49/3` instead of `21` in degree `2`;
* the three-point Gauss measure is `μ`.
-/

public section

open Matrix MeasureTheory Polynomial TauCeti.OrthogonalPolynomials

namespace TauCeti.Examples.SpectralGaussQuadrature

/-- The scalar spectral measure of `diag(1, 2, 4)` at `(1, 1, 1)`. -/
noncomputable def specMeasure : Measure ℝ :=
  (isHermitian_diagonal ![(1 : ℝ), 2, 4]).vectorSpectralMeasure ![1, 1, 1]

/-- The defining equation of `specMeasure`. -/
theorem specMeasure_def :
    specMeasure = (isHermitian_diagonal ![(1 : ℝ), 2, 4]).vectorSpectralMeasure ![1, 1, 1] :=
  (rfl)

/-- The `j`-th moment of the spectral measure is `1 + 2ʲ + 4ʲ`. -/
theorem integral_pow (j : ℕ) : ∫ x, x ^ j ∂specMeasure = 1 + 2 ^ j + 4 ^ j := by
  have h := (isHermitian_diagonal ![(1 : ℝ), 2, 4]).integral_pow_vectorSpectralMeasure ![1, 1, 1] j
  simpa [specMeasure, diagonal_pow, mulVec_diagonal, dotProduct, Fin.sum_univ_three] using h

/-- The spectral measure has finite moments. -/
theorem integrable_pow (n : ℕ) : Integrable (fun x : ℝ ↦ x ^ n) specMeasure := by
  rw [specMeasure_def]
  exact IsHermitian.integrable_vectorSpectralMeasure _ _ _

/-- The support of the spectral measure is `{1, 2, 4}`. -/
theorem support_specMeasure : specMeasure.support = {1, 2, 4} := by
  rw [specMeasure_def]
  refine subset_antisymm (IsHermitian.support_vectorSpectralMeasure_subset _ (fun i ↦ ?_) _) ?_
  · have h := (isHermitian_diagonal ![(1 : ℝ), 2, 4]).eigenvalues_mem_spectrum_real i
    rw [spectrum_diagonal] at h
    obtain ⟨j, hj⟩ := h
    rw [← hj]
    fin_cases j <;> simp
  · have h (i : Fin 3) : ![(1 : ℝ), 2, 4] i ∈
        ((isHermitian_diagonal ![(1 : ℝ), 2, 4]).vectorSpectralMeasure ![1, 1, 1]).support := by
      rw [IsHermitian.mem_support_vectorSpectralMeasure_iff]
      exact ⟨Pi.single i 1, (hasEigenvector_mulVecLin_diagonal _ i).apply_eq_smul,
        by fin_cases i <;> simp⟩
    rintro _ (rfl | rfl | rfl)
    exacts [h 0, h 1, h 2]

/-- The grade of `(1, 1, 1)` is `3`. -/
theorem ncard_support_specMeasure : specMeasure.support.ncard = 3 := by
  rw [support_specMeasure, Set.ncard_eq_three]
  exact ⟨1, 2, 4, by norm_num, by norm_num, by norm_num, rfl⟩

/-- The support of the spectral measure has three points. -/
theorem encard_support : specMeasure.support.encard = (3 : ℕ) := by
  rw [← ncard_support_specMeasure, specMeasure_def,
    (IsHermitian.finite_support_vectorSpectralMeasure _ _).cast_ncard_eq]

/-- The Gauss rule with `k ≤ 3` nodes gives the moments of degree less than `2k`. -/
theorem sum_christoffelNumber_mul_pow {k : ℕ} (hk : k ≤ 3) {j : ℕ} (hj : j < 2 * k) :
    ∑ i, christoffelNumber specMeasure k i * zeros specMeasure k i ^ j = 1 + 2 ^ j + 4 ^ j := by
  have h := integral_eq_sum_christoffelNumber_of_le_encard integrable_pow
    ((Nat.cast_le.2 hk).trans_eq encard_support.symm) (q := X ^ j) (by simpa using hj)
  simp only [eval_pow, eval_X] at h
  rw [← h, integral_pow]

/-- The node of the one-point rule is the mean `7/3`. -/
theorem zeros_one_eq : zeros specMeasure 1 0 = 7 / 3 := by
  have h0 := integral_pow 0
  have h1 := integral_pow 1
  simp only [pow_zero, integral_const, smul_eq_mul, mul_one, pow_one] at h0 h1
  rw [zeros_one, h0, h1]
  norm_num

/-- The weight of the one-point rule is the total mass `3`. -/
theorem christoffelNumber_one_eq : christoffelNumber specMeasure 1 0 = 3 := by
  have h := IsHermitian.star_dotProduct_aeval_mulVec_eq_sum_christoffelNumber
    (isHermitian_diagonal ![(1 : ℝ), 2, 4]) ![1, 1, 1] (k := 1) (q := 1)
    (by rw [← specMeasure, ncard_support_specMeasure]; norm_num) (by simp)
  rw [← specMeasure] at h
  simp [dotProduct, Fin.sum_univ_three] at h
  linarith

/-- The one-point rule is not exact in degree `2`: it gives `49/3` for the second moment `21`. -/
theorem one_point_rule_sq :
    ∑ i, christoffelNumber specMeasure 1 i * zeros specMeasure 1 i ^ 2 = 49 / 3 ∧
      ∫ x, x ^ 2 ∂specMeasure = 21 := by
  rw [Fin.sum_univ_one, christoffelNumber_one_eq, zeros_one_eq, integral_pow]
  norm_num

/-- The three-point Gauss measure is the spectral measure `δ₁ + δ₂ + δ₄`. -/
theorem gaussMeasure_three :
    gaussMeasure specMeasure 3 = Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 4 := by
  have h := IsHermitian.gaussMeasure_vectorSpectralMeasure_ncard_support
    (isHermitian_diagonal ![(1 : ℝ), 2, 4]) ![1, 1, 1]
  rw [← specMeasure, ncard_support_specMeasure] at h
  rw [h]
  have : IsFiniteMeasure specMeasure := by rw [specMeasure]; infer_instance
  refine Measure.ext_of_forall_lt_card_integral_pow_eq_of_support {1, 2, 4} ?_ ?_ fun j _ ↦ ?_
  · have hs := Measure.measure_compl_support (μ := specMeasure)
    rw [support_specMeasure] at hs
    simpa using hs
  · simp
  · have hI (a : ℝ) : Integrable (fun x : ℝ ↦ x ^ j) (Measure.dirac a) :=
      integrable_dirac eNorm_lt_top
    rw [integral_pow, integral_add_measure ((hI 1).add_measure (hI 2)) (hI 4),
      integral_add_measure (hI 1) (hI 2)]
    simp

end TauCeti.Examples.SpectralGaussQuadrature
