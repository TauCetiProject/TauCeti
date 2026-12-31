/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.Lanczos.JFraction
public import TauCeti.Examples.Analysis.Matrix.SpectralMeasure.GaussQuadrature
import Mathlib.Tactic.NormNum

/-!
# Checks for the J-fraction of a spectral measure

For `A = diag(1, 2, 4)` and `b = (1, 1, 1)` the scalar spectral measure `μ` of `A` at `b` is
`δ₁ + δ₂ + δ₄`. Its recurrence coefficients are `α = 7/3, 59/21, 13/7` and `β₁ = 14/9`,
`β₂ = 27/49`. At `z = 3` the convergents `F_k` of its J-fraction satisfy

* `3 F₁(3) = 9/2`, which is `w₀ / (3 - θ₀)` for the one-point Gauss rule, of weight `3` at `7/3`;
* `3 F₂(3) = -2/5`, the value at `3` of the Stieltjes transform of the two-point Gauss rule;
* `3 F₃(3) = 1/2`, which is `∫ (3 - x)⁻¹ dμ(x) = 1/2 + 1 - 1`: the J-fraction terminates in the
  Stieltjes transform of `μ`.
-/

public section

open Matrix MeasureTheory Polynomial TauCeti.OrthogonalPolynomials

namespace TauCeti.Examples.SpectralGaussQuadrature

/-- The spectral measure is `δ₁ + δ₂ + δ₄`, so integrals against it are sums of three values. -/
theorem integral_specMeasure (f : ℝ → ℂ) : ∫ x, f x ∂specMeasure = f 1 + f 2 + f 4 := by
  have hI (a : ℝ) : Integrable f (Measure.dirac a) := integrable_dirac eNorm_lt_top
  have h := IsHermitian.gaussMeasure_vectorSpectralMeasure_ncard_support
    (isHermitian_diagonal ![(1 : ℝ), 2, 4]) ![1, 1, 1]
  rw [← specMeasure_def, ncard_support_specMeasure, gaussMeasure_three] at h
  rw [← h, integral_add_measure ((hI 1).add_measure (hI 2)) (hI 4),
    integral_add_measure (hI 1) (hI 2)]
  simp

/-- The total mass is `3`. -/
theorem measureReal_univ : specMeasure.real Set.univ = 3 := by
  have h := integral_pow 0
  norm_num at h
  exact h

/-- The spectral measure has finite moments. -/
theorem integrable_pow (n : ℕ) : Integrable (fun x : ℝ ↦ x ^ n) specMeasure := by
  rw [specMeasure_def]
  exact IsHermitian.integrable_vectorSpectralMeasure _ _ _

/-- The support of the spectral measure has three points. -/
theorem encard_support : specMeasure.support.encard = (3 : ℕ) := by
  rw [← ncard_support_specMeasure, specMeasure_def,
    (IsHermitian.finite_support_vectorSpectralMeasure _ _).cast_ncard_eq]

private theorem integral_real (f : ℝ → ℝ) : ∫ x, f x ∂specMeasure = f 1 + f 2 + f 4 := by
  exact_mod_cast (integral_ofReal (𝕜 := ℂ) (f := f)).symm.trans (integral_specMeasure _)

/-- The first diagonal coefficient is `α₀ = 7/3`. -/
theorem alpha_zero : alpha specMeasure 0 = 7 / 3 := by
  rw [alpha_def, normSqX_def, normSq_def, pairing_def, integral_real, integral_real]
  norm_num

private theorem monic_one_eq : monic specMeasure 1 = X - C (7 / 3) := by
  rw [monic_one_eq_X_sub_C_alpha, alpha_zero]

/-- The second diagonal coefficient is `α₁ = 59/21`. -/
theorem alpha_one : alpha specMeasure 1 = 59 / 21 := by
  rw [alpha_def, normSqX_def, normSq_def, pairing_def, integral_real, integral_real, monic_one_eq]
  norm_num

/-- The first off-diagonal coefficient is `β₁ = 14/9`. -/
theorem beta_one : beta specMeasure 1 = 14 / 9 := by
  rw [beta_succ, normSq_def, normSq_def, pairing_def, pairing_def, integral_real, integral_real,
    monic_one_eq]
  norm_num

/-- The monic orthogonal polynomial of degree `2`, in the form of its recurrence. -/
theorem monic_two_eq :
    monic specMeasure 2 = (X - C (59 / 21)) * (X - C (7 / 3)) - C (14 / 9) := by
  rw [monic_eq_monicThreeTerm_of_le_encard integrable_pow (by rw [encard_support]; norm_num),
    monicThreeTerm_two, alpha_zero, alpha_one, beta_one]

/-- The third diagonal coefficient is `α₂ = 13/7`. -/
theorem alpha_two : alpha specMeasure 2 = 13 / 7 := by
  rw [alpha_def, normSqX_def, normSq_def, pairing_def, integral_real, integral_real, monic_two_eq]
  norm_num

/-- The second off-diagonal coefficient is `β₂ = 27/49`. -/
theorem beta_two : beta specMeasure 2 = 27 / 49 := by
  rw [beta_succ, normSq_def, normSq_def, pairing_def, pairing_def, integral_real, integral_real,
    monic_one_eq, monic_two_eq]
  norm_num

/-- The J-fraction of the spectral measure. -/
noncomputable def specFraction (z : ℂ) : GenContFract ℂ :=
  jFraction (fun j ↦ (alpha specMeasure j : ℂ)) (fun j ↦ (beta specMeasure j : ℂ)) z

/-- The defining equation of `specFraction`. -/
theorem specFraction_def (z : ℂ) : specFraction z =
    jFraction (fun j ↦ (alpha specMeasure j : ℂ)) (fun j ↦ (beta specMeasure j : ℂ)) z :=
  (rfl)

/-- The first convergent at `3`: `3 F₁(3) = 9/2`. -/
theorem convs_one : 3 * (specFraction 3).convs 1 = 9 / 2 := by
  rw [specFraction_def, convs_jFraction]
  simp only [corecursive_one, monicThreeTerm_one, alpha_zero, eval_sub, eval_X, eval_C, eval_one]
  norm_num

/-- The second convergent at `3`: `3 F₂(3) = -2/5`. -/
theorem convs_two : 3 * (specFraction 3).convs 2 = -2 / 5 := by
  rw [specFraction_def, convs_jFraction]
  simp only [corecursive_two, monicThreeTerm_two, alpha_zero, alpha_one, beta_one, eval_sub,
    eval_mul, eval_X, eval_C]
  norm_num

/-- The third convergent at `3`: `3 F₃(3) = 1/2`. -/
theorem convs_three : 3 * (specFraction 3).convs 3 = 1 / 2 := by
  rw [specFraction_def, convs_jFraction]
  simp only [corecursive_add_two, monicThreeTerm_add_two, corecursive_one, corecursive_zero,
    monicThreeTerm_one, monicThreeTerm_zero, zero_add, Nat.reduceAdd, alpha_zero, alpha_one,
    alpha_two, beta_one, beta_two, eval_sub, eval_mul, eval_X, eval_C, eval_one, eval_zero]
  norm_num

/-- The Stieltjes transform of the one-point Gauss rule at `3` is the first convergent. -/
theorem one_point_rule_eq_convs :
    ∑ i, (christoffelNumber specMeasure 1 i : ℂ) / (3 - zeros specMeasure 1 i) =
      3 * (specFraction 3).convs 1 := by
  rw [convs_one, Fin.sum_univ_one, christoffelNumber_one_eq, zeros_one_eq]
  norm_num

/-- The Stieltjes transform at `3` of the two-point Gauss rule, whose nodes are `(18 ± √79) / 7`,
is `-2/5`. -/
theorem two_point_rule_eq :
    ∑ i, (christoffelNumber specMeasure 2 i : ℂ) / (3 - zeros specMeasure 2 i) = -2 / 5 := by
  have hz : aeval (3 : ℂ) (monic specMeasure 2) ≠ 0 := by
    rw [monic_two_eq]
    simp only [map_sub, map_mul, aeval_X, aeval_C, Complex.coe_algebraMap]
    norm_num
  have h := IsHermitian.sum_christoffelNumber_vectorSpectralMeasure_div_eq_convs
    (isHermitian_diagonal ![(1 : ℝ), 2, 4]) ![1, 1, 1] (k := 2) (z := 3)
    (by rw [← specMeasure_def, ncard_support_specMeasure]; norm_num) (by rwa [← specMeasure_def])
  have hb : ‖WithLp.toLp 2 ![(1 : ℝ), 1, 1]‖ ^ 2 = 3 := by
    rw [← measureReal_univ, specMeasure_def, IsHermitian.vectorSpectralMeasure_real_univ]
  rw [← Complex.ofReal_pow, hb, ← specMeasure_def, ← specFraction_def] at h
  exact h.trans (by exact_mod_cast convs_two)

/-- The Stieltjes transform of the spectral measure at `3` is the third convergent `1/2`. -/
theorem integral_inv_sub_eq_convs :
    ∫ x : ℝ, (3 - (x : ℂ))⁻¹ ∂specMeasure = 3 * (specFraction 3).convs 3 := by
  rw [convs_three, integral_specMeasure]
  norm_num

end TauCeti.Examples.SpectralGaussQuadrature
