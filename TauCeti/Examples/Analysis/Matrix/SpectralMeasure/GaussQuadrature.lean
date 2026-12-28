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

* the one-point Gauss rule has the weight `3` at the node `7/3`. It is exact in degrees `0` and
  `1`, and gives `49/3` instead of `21` in degree `2`;
* the three-point Gauss measure is `μ`.
-/

public section

open Matrix MeasureTheory TauCeti.OrthogonalPolynomials

namespace TauCeti.Examples.SpectralGaussQuadrature

/-- `diag(1, 2, 4)` is Hermitian. -/
theorem isHermitian_diagonal : (diagonal ![(1 : ℝ), 2, 4]).IsHermitian :=
  isHermitian_diagonal_iff.2 fun _ ↦ .all _

/-- The scalar spectral measure of `diag(1, 2, 4)` at `(1, 1, 1)`. -/
noncomputable def specMeasure : Measure ℝ :=
  isHermitian_diagonal.vectorSpectralMeasure ![1, 1, 1]

/-- The `j`-th moment of the spectral measure is `1 + 2ʲ + 4ʲ`. -/
theorem integral_pow (j : ℕ) : ∫ x, x ^ j ∂specMeasure = 1 + 2 ^ j + 4 ^ j := by
  have h := isHermitian_diagonal.integral_pow_vectorSpectralMeasure ![1, 1, 1] j
  simpa [specMeasure, diagonal_pow, mulVec_diagonal, dotProduct, Fin.sum_univ_three] using h

/-- The support of the spectral measure is `{1, 2, 4}`. -/
theorem support_specMeasure : specMeasure.support = {1, 2, 4} := by
  ext t
  rw [specMeasure, isHermitian_diagonal.mem_support_vectorSpectralMeasure_iff]
  constructor
  · rintro ⟨v, hv, hb⟩
    by_contra ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
    have h (i : Fin 3) := congrFun hv i
    simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, RCLike.ofReal_real_eq_id, id] at h
    have hv0 : v = 0 := by
      ext i
      have hi := h i
      fin_cases i
      · exact (mul_eq_mul_right_iff.1 hi).resolve_left (Ne.symm ht.1)
      · exact (mul_eq_mul_right_iff.1 hi).resolve_left (Ne.symm ht.2.1)
      · exact (mul_eq_mul_right_iff.1 hi).resolve_left (Ne.symm ht.2.2)
    simp [hv0] at hb
  · rintro (rfl | rfl | rfl)
    · exact ⟨Pi.single 0 1, by ext i; fin_cases i <;> simp [mulVec_diagonal], by simp⟩
    · exact ⟨Pi.single 1 1, by ext i; fin_cases i <;> simp [mulVec_diagonal], by simp⟩
    · exact ⟨Pi.single 2 1, by ext i; fin_cases i <;> simp [mulVec_diagonal], by simp⟩

/-- The grade of `(1, 1, 1)` is `3`. -/
theorem ncard_support_specMeasure : specMeasure.support.ncard = 3 := by
  rw [support_specMeasure, Set.ncard_eq_three]
  exact ⟨1, 2, 4, by norm_num, by norm_num, by norm_num, rfl⟩

/-- The node of the one-point rule is the mean `7/3`. -/
theorem zeros_one_eq : zeros specMeasure 1 0 = 7 / 3 := by
  have h0 := integral_pow 0
  have h1 := integral_pow 1
  simp only [pow_zero, integral_const, smul_eq_mul, mul_one, pow_one] at h0 h1
  rw [zeros_one, h0, h1]
  norm_num

/-- The weight of the one-point rule is the total mass `3`. -/
theorem christoffelNumber_one_eq : christoffelNumber specMeasure 1 0 = 3 := by
  have h := isHermitian_diagonal.star_dotProduct_aeval_mulVec_eq_sum_christoffelNumber
    ![1, 1, 1] (k := 1) (q := 1) (by rw [← specMeasure, ncard_support_specMeasure]; norm_num)
    (by simp)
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
  have h := isHermitian_diagonal.gaussMeasure_vectorSpectralMeasure_ncard_support ![1, 1, 1]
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
