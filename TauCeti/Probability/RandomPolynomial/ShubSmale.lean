/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.Analysis.InnerProductSpace.FubiniStudy.Volume
public import TauCeti.Analysis.PDE.PoissonIntegral.Euclidean
public import TauCeti.Probability.RandomPolynomial.Kostlan
import TauCeti.Probability.RandomField.Excursion.KacRice.IndependentLevel
import TauCeti.Probability.RandomPolynomial.Kostlan.IndependentLevel

/-!
# The Shub–Smale theorem

A Shub–Smale system consists of `m` independent Kostlan polynomials in `m` real variables, of
degrees `d₁, …, dₘ`: the coefficients are independent centred Gaussian variables whose variances
are the multinomial weights `TauCeti.kostlanWeight`. The Shub–Smale theorem says that the common
real zeros of the system have intensity

`π^{-(m+1)/2} Γ((m+1)/2) (d₁ ⋯ dₘ)^{1/2} (1 + ‖t‖²)^{-(m+1)/2}`

on `ℝᵐ`, so that their mean number is `(d₁ ⋯ dₘ)^{1/2}`, the square root of the Bézout number.
This file defines the intensity, computes its total mass and proves the theorem.

The intensity is a multiple of the volume density of the Fubini–Study metric of real projective
space. It is also `(d₁ ⋯ dₘ)^{1/2}` times the Euclidean Poisson kernel at height `1`, so its
integral over `ℝᵐ` is `(d₁ ⋯ dₘ)^{1/2}`.

The constant coefficients of the system are independent of the others, so the common zeros are the
points where the nonconstant part of the system attains an independent Gaussian level, and the
Kac–Rice formula at an independent random level counts them. That formula needs no nondegeneracy, so
the theorem holds for all `m` and all degrees: for `m = 0`, where the only point of `ℝ⁰` is a common
zero of the empty system, and when some degree is `0`, where almost surely there are no common
zeros. In the second case nothing needs to be assumed about the other polynomials, and this is
stated separately.

## Main definitions

* `TauCeti.shubSmaleIntensity d`: the intensity for the degrees `d`.

## Main results

* `TauCeti.shubSmaleIntensity_eq_mul_sqrt_prod_mul_det`: in terms of the Fubini–Study metric `M`,
  the intensity is `π^{-(m+1)/2} Γ((m+1)/2) (d₁ ⋯ dₘ det M(t))^{1/2}`.
* `TauCeti.commonZeroIntensity_diagonal_kostlanWeight_monomial`: for equal degrees it is the
  Edelman–Kostlan intensity of common zeros `Matrix.commonZeroIntensity` of the Kostlan system.
* `TauCeti.shubSmaleIntensity_eq_sqrt_prod_mul_euclideanPoissonKernel`: it is `(d₁ ⋯ dₘ)^{1/2}`
  times the Euclidean Poisson kernel at height `1`.
* `TauCeti.lintegral_shubSmaleIntensity`: its integral over `ℝᵐ` is `(d₁ ⋯ dₘ)^{1/2}`.
* `TauCeti.shubSmaleIntensity_fin_one`: for `m = 1` it is `d^{1/2} / (π (1 + t²))`, the zero
  intensity of a Kostlan polynomial of degree `d`.
* `TauCeti.lintegral_encard_commonZeros_kostlan_eq_setLIntegral`: the mean number of common zeros
  of the system in a Borel set is the integral of the intensity over it.
* `TauCeti.lintegral_encard_commonZeros_kostlan`: the mean number of common real zeros of the system
  is `(d₁ ⋯ dₘ)^{1/2}`.
* `TauCeti.lintegral_encard_commonZeros_kostlan_of_degree_eq_zero`: if some degree is `0`, the
  mean number of common zeros in any set is the integral of the intensity over it, namely `0`, with
  no assumptions on the other polynomials.

## References

* M. Shub and S. Smale, *Complexity of Bezout's theorem II: volumes and probabilities*, in
  Computational Algebraic Geometry, Progr. Math. 109 (1993), 267–285.
* J.-M. Azaïs and M. Wschebor, *On the roots of a random system of equations. The theorem of
  Shub and Smale and some extensions*, Found. Comput. Math. 5 (2005), Theorem 3 and §5.1.
* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*, Bull. Amer.
  Math. Soc. 32 (1995), §7.2.
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Real TauCeti.Probability

namespace TauCeti

variable {m : ℕ}

/-- The Shub–Smale intensity
`π^{-(m+1)/2} Γ((m+1)/2) (d₁ ⋯ dₘ)^{1/2} (1 + ‖t‖²)^{-(m+1)/2}` of the common real zeros of `m`
independent Kostlan polynomials in `m` variables, of degrees `d₁, …, dₘ`. -/
def shubSmaleIntensity (d : Fin m → ℕ) (t : EuclideanSpace ℝ (Fin m)) : ℝ :=
  π ^ (-((m : ℝ) + 1) / 2) * Gamma (((m : ℝ) + 1) / 2) * √(∏ i, (d i : ℝ)) *
    (1 + ‖t‖ ^ 2) ^ (-((m : ℝ) + 1) / 2)

/-- The defining formula of the Shub–Smale intensity. -/
theorem shubSmaleIntensity_def (d : Fin m → ℕ) (t : EuclideanSpace ℝ (Fin m)) :
    shubSmaleIntensity d t = π ^ (-((m : ℝ) + 1) / 2) * Gamma (((m : ℝ) + 1) / 2) *
      √(∏ i, (d i : ℝ)) * (1 + ‖t‖ ^ 2) ^ (-((m : ℝ) + 1) / 2) := (rfl)

/-- The Shub–Smale intensity is a multiple of the volume density of the Fubini–Study metric `M`:
it is `π^{-(m+1)/2} Γ((m+1)/2) (d₁ ⋯ dₘ det M(t))^{1/2}`. -/
theorem shubSmaleIntensity_eq_mul_sqrt_prod_mul_det (d : Fin m → ℕ)
    (t : EuclideanSpace ℝ (Fin m)) :
    shubSmaleIntensity d t = π ^ (-((m : ℝ) + 1) / 2) * Gamma (((m : ℝ) + 1) / 2) *
      √((∏ i, (d i : ℝ)) * (fubiniStudyMetric t).det) := by
  rw [sqrt_mul (by positivity), EuclideanSpace.sqrt_det_fubiniStudyMetric, Fintype.card_fin,
    shubSmaleIntensity_def, mul_assoc _ √_]

/-- **The Edelman–Kostlan intensity of a Kostlan system of equal degrees.** For `m` Kostlan
polynomials in `m` variables, all of degree `d`, the intensity of common zeros
`Matrix.commonZeroIntensity` of the covariance `diag w` of the Kostlan weights and the monomials is
the Shub–Smale intensity. -/
@[simp]
theorem commonZeroIntensity_diagonal_kostlanWeight_monomial (d : ℕ)
    (t : EuclideanSpace ℝ (Fin m)) :
    (diagonal (kostlanWeight (m := m) (d := d))).commonZeroIntensity (fun j ↦ j.monomial) t =
      shubSmaleIntensity (fun _ ↦ d) t := by
  rw [commonZeroIntensity_def, fubiniStudyPullback_diagonal_kostlanWeight_monomial, det_smul,
    shubSmaleIntensity_eq_mul_sqrt_prod_mul_det, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- The Shub–Smale intensity is `(d₁ ⋯ dₘ)^{1/2}` times the Euclidean Poisson kernel at height
`1`. -/
theorem shubSmaleIntensity_eq_sqrt_prod_mul_euclideanPoissonKernel (d : Fin m → ℕ)
    (t : EuclideanSpace ℝ (Fin m)) :
    shubSmaleIntensity d t = √(∏ i, (d i : ℝ)) * euclideanPoissonKernel 1 t := by
  rw [shubSmaleIntensity_def, euclideanPoissonKernel_def, neg_div, rpow_neg pi_nonneg,
    rpow_neg (by positivity), one_pow]
  ring

/-- The Shub–Smale intensity is nonnegative. -/
theorem shubSmaleIntensity_nonneg (d : Fin m → ℕ) (t : EuclideanSpace ℝ (Fin m)) :
    0 ≤ shubSmaleIntensity d t := by
  rw [shubSmaleIntensity_eq_sqrt_prod_mul_euclideanPoissonKernel]
  exact mul_nonneg (sqrt_nonneg _) (euclideanPoissonKernel_nonneg zero_le_one t)

/-- If some degree is `0`, the Shub–Smale intensity vanishes. -/
theorem shubSmaleIntensity_eq_zero {d : Fin m → ℕ} {i : Fin m} (hi : d i = 0)
    (t : EuclideanSpace ℝ (Fin m)) : shubSmaleIntensity d t = 0 := by
  rw [shubSmaleIntensity_def, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
  simp

/-- The Shub–Smale intensity is continuous. -/
@[fun_prop]
theorem continuous_shubSmaleIntensity (d : Fin m → ℕ) : Continuous (shubSmaleIntensity d) := by
  simp_rw [funext (shubSmaleIntensity_eq_sqrt_prod_mul_euclideanPoissonKernel d)]
  fun_prop

/-- With no variables and no polynomials the Shub–Smale intensity is `1`. -/
@[simp]
theorem shubSmaleIntensity_fin_zero (d : Fin 0 → ℕ) (t : EuclideanSpace ℝ (Fin 0)) :
    shubSmaleIntensity d t = 1 := by
  have h : √π ≠ 0 := (sqrt_pos.2 pi_pos).ne'
  rw [shubSmaleIntensity_def, Subsingleton.elim t 0]
  simp [neg_div, rpow_neg pi_nonneg, ← sqrt_eq_rpow, Gamma_one_half_eq, h, ← one_div]

/-- For one polynomial of degree `d` in one variable the Shub–Smale intensity is
`d^{1/2} / (π (1 + t²))`. -/
theorem shubSmaleIntensity_fin_one (d : Fin 1 → ℕ) (t : EuclideanSpace ℝ (Fin 1)) :
    shubSmaleIntensity d t = √(d 0) / (π * (1 + t 0 ^ 2)) := by
  rw [shubSmaleIntensity_def, EuclideanSpace.real_norm_sq_eq]
  norm_num [rpow_neg_one]
  field_simp

/-- The Shub–Smale intensity is integrable. -/
theorem integrable_shubSmaleIntensity (d : Fin m → ℕ) : Integrable (shubSmaleIntensity d) := by
  simp_rw [funext (shubSmaleIntensity_eq_sqrt_prod_mul_euclideanPoissonKernel d)]
  exact (integrable_euclideanPoissonKernel 1).const_mul _

/-- **The total mass of the Shub–Smale intensity** is `(d₁ ⋯ dₘ)^{1/2}`, the square root of the
Bézout number of the system. -/
theorem integral_shubSmaleIntensity (d : Fin m → ℕ) :
    ∫ t, shubSmaleIntensity d t = √(∏ i, (d i : ℝ)) := by
  simp_rw [shubSmaleIntensity_eq_sqrt_prod_mul_euclideanPoissonKernel]
  rw [integral_const_mul, integral_euclideanPoissonKernel one_pos, mul_one]

/-- The total mass of the Shub–Smale intensity, as a lower integral. -/
theorem lintegral_shubSmaleIntensity (d : Fin m → ℕ) :
    ∫⁻ t, ENNReal.ofReal (shubSmaleIntensity d t) = ENNReal.ofReal √(∏ i, (d i : ℝ)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_shubSmaleIntensity d)
    (.of_forall (shubSmaleIntensity_nonneg d)), integral_shubSmaleIntensity]

/-! ### The mean number of common zeros -/

section CommonZeros

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The Shub–Smale theorem when some degree is `0`.** If the polynomial `i` of the system has
degree `d i = 0` and its coefficient vector has law `N(μ, diag w)`, `w` the Kostlan weights (a
Kostlan polynomial has `μ = 0`), then in every set both the mean number of common zeros and the
integral of the Shub–Smale intensity are `0`. Nothing is assumed about the other polynomials. -/
theorem lintegral_encard_commonZeros_kostlan_of_degree_eq_zero {d : Fin m → ℕ}
    {a : (i : Fin m) → Ω → EuclideanSpace ℝ (MultiIndex m (d i))} {i : Fin m} (hi : d i = 0)
    {μ : EuclideanSpace ℝ (MultiIndex m (d i))}
    (ha : HasLaw (a i) (multivariateGaussian μ (diagonal kostlanWeight)) P)
    (B : Set (EuclideanSpace ℝ (Fin m))) :
    ∫⁻ ω, {t ∈ B | ∀ i, ∑ j, a i ω j * j.monomial t = 0}.encard ∂P =
      ∫⁻ t in B, ENNReal.ofReal (shubSmaleIntensity d t) := by
  simp only [shubSmaleIntensity_eq_zero hi, ENNReal.ofReal_zero, lintegral_zero]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_forall_sum_mul_monomial_ne_zero_of_degree_eq_zero hi ha] with ω hω
  simpa [Set.eq_empty_iff_forall_notMem] using fun t _ ↦ ⟨i, hω t⟩

/-- **The Shub–Smale theorem**, with intensities. If the coefficient vectors `a i` of `m`
polynomials in `m` variables, of degrees `d i`, are independent, and the coefficients of each are
independent centred Gaussian variables with the Kostlan weights as variances, then the mean number
of common zeros in a Borel set `B` is the integral over `B` of the Shub–Smale intensity
`π^{-(m+1)/2} Γ((m+1)/2) (d₁ ⋯ dₘ)^{1/2} (1 + ‖t‖²)^{-(m+1)/2}`. -/
theorem lintegral_encard_commonZeros_kostlan_eq_setLIntegral {d : Fin m → ℕ}
    {a : (i : Fin m) → Ω → EuclideanSpace ℝ (MultiIndex m (d i))}
    (ha : ∀ i, HasLaw (a i) (multivariateGaussian 0 (diagonal kostlanWeight)) P)
    (hind : iIndepFun a P) {B : Set (EuclideanSpace ℝ (Fin m))} (hB : MeasurableSet B) :
    ∫⁻ ω, {t ∈ B | ∀ i, ∑ j, a i ω j * j.monomial t = 0}.encard ∂P =
      ∫⁻ t in B, ENNReal.ofReal (shubSmaleIntensity d t) := by
  have := hind.isProbabilityMeasure
  -- The common zeros are the points where the nonconstant part attains an independent level.
  simp_rw [forall_sum_mul_monomial_eq_zero_iff, shubSmaleIntensity_def]
  rw [lintegral_encard_levelSet_eq_of_indepFun
    (hasLaw_nonconstantCoeff_kostlan ha hind).aemeasurable
    (measurable_multivariateGaussianPDF _ _).aemeasurable
    (hasLaw_neg_constantCoeff_kostlan ha hind)
    (indepFun_nonconstantCoeff_neg_constantCoeff_kostlan ha hind)
    measurable_uncurry_kostlanNonconstantPart hB
    (.of_forall fun x t _ ↦ differentiable_kostlanNonconstantPart x t)]
  simp_rw [lintegral_abs_det_fderiv_mul_multivariateGaussianPDF_kostlan ha hind]

/-- **The Shub–Smale theorem.** `m` independent Kostlan polynomials in `m` variables, of degrees
`d₁, …, dₘ`, have on average exactly `(d₁ ⋯ dₘ)^{1/2}` common real zeros, the square root of the
Bézout number. -/
theorem lintegral_encard_commonZeros_kostlan {d : Fin m → ℕ}
    {a : (i : Fin m) → Ω → EuclideanSpace ℝ (MultiIndex m (d i))}
    (ha : ∀ i, HasLaw (a i) (multivariateGaussian 0 (diagonal kostlanWeight)) P)
    (hind : iIndepFun a P) :
    ∫⁻ ω, {t : EuclideanSpace ℝ (Fin m) | ∀ i, ∑ j, a i ω j * j.monomial t = 0}.encard ∂P =
      ENNReal.ofReal √(∏ i, (d i : ℝ)) := by
  simpa [lintegral_shubSmaleIntensity] using
    lintegral_encard_commonZeros_kostlan_eq_setLIntegral ha hind .univ

end CommonZeros

end TauCeti
