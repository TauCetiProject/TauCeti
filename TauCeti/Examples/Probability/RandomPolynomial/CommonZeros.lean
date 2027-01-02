/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomPolynomial.CommonZeros
public import TauCeti.Probability.RandomPolynomial.ShubSmale

/-!
# Checks of the Edelman–Kostlan formula for systems

The Edelman–Kostlan formula for systems, `Matrix.PosSemidef.lintegral_encard_commonZeros_eq`,
gives the mean number of common zeros of `m` independent Gaussian combinations of the same functions
`φ k` on `ℝᵐ` as the integral of `π^{-(m+1)/2} Γ((m+1)/2) (det G)^{1/2}`, with `G` the pulled-back
Fubini–Study metric. We test it against the Shub–Smale theorem, which is proved independently of it.

* For `m` Kostlan polynomials of one degree `d`, the intensity of the formula is the Shub–Smale
  intensity, so the formula recovers the Shub–Smale density and the mean `d^{m/2}`.
* Negative control: for two random affine equations in the plane, which almost surely have exactly
  one common zero, the formula gives the mean `1`, while the constant `π^{-m/2} = π⁻¹` in place of
  `π^{-3/2} Γ(3/2) = (2π)⁻¹` would give `2`.
* With no variables the intensity is `1`, since `π^{-1/2} Γ(1/2) = 1`: the only point of `ℝ⁰` is a
  common zero of the empty system.

## References

* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*, Bull. Amer.
  Math. Soc. (N.S.) 32 (1995), 1–37, Theorem 7.1 and §7.2.
-/

public section

open Matrix MeasureTheory ProbabilityTheory Real

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}

/-- The Edelman–Kostlan formula for systems, applied to `m` independent Kostlan polynomials of the
same degree `d`, gives the Shub–Smale density of their common zeros
(`TauCeti.lintegral_encard_commonZeros_kostlan_eq_setLIntegral`). -/
example {d : ℕ} {a : Fin m → Ω → EuclideanSpace ℝ (MultiIndex m d)}
    (ha : ∀ i, HasLaw (a i) (multivariateGaussian 0 (diagonal kostlanWeight)) P)
    (hind : iIndepFun a P) {B : Set (EuclideanSpace ℝ (Fin m))} (hB : MeasurableSet B) :
    ∫⁻ ω, {t ∈ B | ∀ i, ∑ j, a i ω j * j.monomial t = 0}.encard ∂P =
      ∫⁻ t in B, ENNReal.ofReal (shubSmaleIntensity (fun _ ↦ d) t) := by
  simpa using (PosSemidef.diagonal fun j ↦ (kostlanWeight_pos j).le).lintegral_encard_commonZeros_eq
    ha hind isOpen_univ (fun j ↦ j.differentiable_monomial.differentiableOn) hB (Set.subset_univ B)
    fun t _ ↦ by simp only [monomial_dotProduct_diagonal_kostlanWeight_mulVec_monomial]; positivity

/-- The total mass of the Edelman–Kostlan intensity of `m` Kostlan polynomials of the same degree
`d` is `d^{m/2}`, the Shub–Smale mean number of their common real zeros
(`TauCeti.lintegral_encard_commonZeros_kostlan`). -/
example (d : ℕ) :
    ∫⁻ t : EuclideanSpace ℝ (Fin m), ENNReal.ofReal
        ((diagonal (kostlanWeight (m := m) (d := d))).commonZeroIntensity (fun j ↦ j.monomial) t) =
      ENNReal.ofReal √((d : ℝ) ^ m) := by
  simp [lintegral_shubSmaleIntensity]

/-- For two random affine equations in the plane, the Edelman–Kostlan intensity has total mass `1`:
the system almost surely has exactly one solution
(`TauCeti.ae_existsUnique_commonZero_kostlan_degree_one`). The Kostlan weights of degree `1` are all
`1`, so the coefficients are independent standard normal variables. -/
example :
    ∫⁻ t : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal
        ((diagonal (kostlanWeight (m := 2) (d := 1))).commonZeroIntensity (fun j ↦ j.monomial) t) =
      1 := by
  simp [lintegral_shubSmaleIntensity]

/-- **Negative control for the constant of the Edelman–Kostlan formula for systems.** For two random
affine equations in the plane, replacing the constant `π^{-3/2} Γ(3/2) = (2π)⁻¹` of the intensity by
`π⁻¹` gives total mass `2`, although the system almost surely has exactly one solution
(`TauCeti.ae_existsUnique_commonZero_kostlan_degree_one`). -/
theorem lintegral_inv_pi_mul_sqrt_det_fubiniStudyPullback_kostlan_degree_one :
    ∫⁻ t : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (π⁻¹ * √((diagonal (kostlanWeight (m := 2)
        (d := 1))).fubiniStudyPullback (fun j ↦ j.monomial) t).det) = 2 := by
  simp only [fubiniStudyPullback_diagonal_kostlanWeight_monomial, Nat.cast_one, one_smul]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_sqrt_det_fubiniStudyMetric.const_mul _)
    (.of_forall fun _ ↦ by positivity), integral_const_mul, integral_sqrt_det_fubiniStudyMetric,
    Fintype.card_fin]
  rw [show (((2 : ℕ) : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, rpow_add pi_pos, rpow_one,
    Gamma_add_one (by norm_num), Gamma_one_half_eq, ← sqrt_eq_rpow]
  field_simp [pi_pos.ne', (sqrt_pos.2 pi_pos).ne']
  norm_num

/-- With no variables, the Edelman–Kostlan intensity of common zeros is `1`, whatever the
covariance and the functions: `π^{-1/2} Γ(1/2) = 1`, and the empty determinant is `1`. -/
example {ι : Type*} [Fintype ι] (S : Matrix ι ι ℝ) (φ : ι → EuclideanSpace ℝ (Fin 0) → ℝ)
    (t : EuclideanSpace ℝ (Fin 0)) : S.commonZeroIntensity φ t = 1 := by
  rw [commonZeroIntensity_def, det_isEmpty, sqrt_one, mul_one, Fintype.card_fin, Nat.cast_zero,
    zero_add, neg_div, rpow_neg pi_nonneg, ← sqrt_eq_rpow, Gamma_one_half_eq]
  exact inv_mul_cancel₀ (sqrt_pos.2 pi_pos).ne'

end TauCeti
