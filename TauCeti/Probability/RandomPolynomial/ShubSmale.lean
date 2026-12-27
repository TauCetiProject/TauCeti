/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.Analysis.InnerProductSpace.FubiniStudy.Volume
public import TauCeti.Probability.RandomPolynomial.Kostlan
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Probability.RandomPolynomial.Nonvanishing

/-!
# The Shub–Smale intensity of common real zeros

A Shub–Smale system consists of `m` independent Kostlan polynomials in `m` real variables, of
degrees `d₁, …, dₘ`: the coefficients are independent centred Gaussian variables whose variances
are the multinomial weights `TauCeti.kostlanWeight`. The Shub–Smale theorem says that the common
real zeros of the system have intensity

`π^{-(m+1)/2} Γ((m+1)/2) (d₁ ⋯ dₘ)^{1/2} (1 + ‖t‖²)^{-(m+1)/2}`

on `ℝᵐ`, so that their mean number is `(d₁ ⋯ dₘ)^{1/2}`, the square root of the Bézout number.

This file is about that intensity. It is a multiple of the volume density of the Fubini–Study
metric of real projective space, and its integral over `ℝᵐ` is `(d₁ ⋯ dₘ)^{1/2}`. The file also
proves that the intensity gives the mean number of common zeros in the two degenerate cases, where
no Kac–Rice formula applies: when some polynomial has degree `0`, so that it is almost surely a
nonzero constant, and when there are no variables and no polynomials. The mean number of common
zeros is not computed here for systems of positive degrees.

## Main definitions

* `TauCeti.shubSmaleIntensity d`: the intensity for the degrees `d`.

## Main results

* `TauCeti.shubSmaleIntensity_eq_sqrt_prod_mul_det`: in terms of the Fubini–Study metric `M`, the
  intensity is `π^{-(m+1)/2} Γ((m+1)/2) (d₁ ⋯ dₘ det M(t))^{1/2}`.
* `TauCeti.lintegral_shubSmaleIntensity`: its integral over `ℝᵐ` is `(d₁ ⋯ dₘ)^{1/2}`.
* `TauCeti.shubSmaleIntensity_fin_one`: for `m = 1` it is `d^{1/2} / (π (1 + t²))`, the zero
  intensity of a Kostlan polynomial of degree `d`.
* `TauCeti.lintegral_encard_commonZeros_kostlan_of_degree_eq_zero` and
  `TauCeti.lintegral_encard_commonZeros_kostlan_fin_zero`: the mean number of common zeros of the
  system in a set is the integral of the intensity when some degree is `0`, and when `m = 0`.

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

open Matrix MeasureTheory ProbabilityTheory Real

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
theorem shubSmaleIntensity_eq_sqrt_prod_mul_det (d : Fin m → ℕ) (t : EuclideanSpace ℝ (Fin m)) :
    shubSmaleIntensity d t = π ^ (-((m : ℝ) + 1) / 2) * Gamma (((m : ℝ) + 1) / 2) *
      √((∏ i, (d i : ℝ)) * (fubiniStudyMetric t).det) := by
  rw [sqrt_mul (by positivity), sqrt_det_fubiniStudyMetric, Fintype.card_fin,
    shubSmaleIntensity_def, mul_assoc _ √_]

/-- The Shub–Smale intensity is nonnegative. -/
theorem shubSmaleIntensity_nonneg (d : Fin m → ℕ) (t : EuclideanSpace ℝ (Fin m)) :
    0 ≤ shubSmaleIntensity d t := by
  have : 0 < Gamma (((m : ℝ) + 1) / 2) := Gamma_pos_of_pos (by positivity)
  rw [shubSmaleIntensity_def]
  positivity

/-- If some degree is `0`, the Shub–Smale intensity vanishes. -/
theorem shubSmaleIntensity_eq_zero {d : Fin m → ℕ} {i : Fin m} (hi : d i = 0)
    (t : EuclideanSpace ℝ (Fin m)) : shubSmaleIntensity d t = 0 := by
  rw [shubSmaleIntensity_def, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
  simp

/-- The Shub–Smale intensity is continuous. -/
@[fun_prop]
theorem continuous_shubSmaleIntensity (d : Fin m → ℕ) : Continuous (shubSmaleIntensity d) := by
  have h (t : EuclideanSpace ℝ (Fin m)) : 1 + ‖t‖ ^ 2 ≠ 0 := by positivity
  simp_rw [funext (shubSmaleIntensity_def d)]
  exact continuous_const.mul ((by fun_prop : Continuous fun t : EuclideanSpace ℝ (Fin m) ↦
    1 + ‖t‖ ^ 2).rpow_const fun t ↦ .inl (h t))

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
  have h := (integrable_sqrt_det_fubiniStudyMetric (ι := Fin m)).const_mul
    (π ^ (-((m : ℝ) + 1) / 2) * Gamma (((m : ℝ) + 1) / 2) * √(∏ i, (d i : ℝ)))
  simpa only [sqrt_det_fubiniStudyMetric, Fintype.card_fin, ← shubSmaleIntensity_def] using h

/-- **The total mass of the Shub–Smale intensity** is `(d₁ ⋯ dₘ)^{1/2}`, the square root of the
Bézout number of the system. -/
theorem integral_shubSmaleIntensity (d : Fin m → ℕ) :
    ∫ t, shubSmaleIntensity d t = √(∏ i, (d i : ℝ)) := by
  have hΓ : Gamma (((m : ℝ) + 1) / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hπ : π ^ (((m : ℝ) + 1) / 2) ≠ 0 := (rpow_pos_of_pos pi_pos _).ne'
  have h := integral_sqrt_det_fubiniStudyMetric (ι := Fin m)
  simp only [sqrt_det_fubiniStudyMetric, Fintype.card_fin] at h
  simp_rw [shubSmaleIntensity_def]
  rw [integral_const_mul, h, neg_div, rpow_neg pi_nonneg]
  field_simp

/-- The total mass of the Shub–Smale intensity, as a lower integral. -/
theorem lintegral_shubSmaleIntensity (d : Fin m → ℕ) :
    ∫⁻ t, ENNReal.ofReal (shubSmaleIntensity d t) = ENNReal.ofReal √(∏ i, (d i : ℝ)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_shubSmaleIntensity d)
    (.of_forall (shubSmaleIntensity_nonneg d)), integral_shubSmaleIntensity]

/-! ### Degenerate systems -/

section Degenerate

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A Kostlan polynomial of degree `0` almost surely has no zeros: it is a nonzero constant. -/
theorem ae_forall_sum_mul_monomial_ne_zero_of_degree_eq_zero {d : ℕ} (hd : d = 0)
    {a : Ω → EuclideanSpace ℝ (MultiIndex m d)}
    (ha : HasLaw a (multivariateGaussian 0 (diagonal kostlanWeight)) P) :
    ∀ᵐ ω ∂P, ∀ t, ∑ j, a ω j * j.monomial t ≠ 0 := by
  subst hd
  have hj (j : MultiIndex m 0) (t : EuclideanSpace ℝ (Fin m)) : j.monomial t = 1 := by
    simp [MultiIndex.monomial_apply]
  have hne : Nonempty (MultiIndex m 0) := ⟨⟨0, by simp⟩⟩
  have h := ae_forall_mem_sum_mul_ne_zero (B := Set.univ) (φ := fun j ↦ j.monomial) (v := 1)
    (PosSemidef.diagonal fun j ↦ (kostlanWeight_pos j).le) ha (fun j t _ ↦ hj j t) (by
      simpa [dotProduct, mulVec_diagonal] using
        Finset.sum_pos (fun j _ ↦ kostlanWeight_pos j) Finset.univ_nonempty)
  simpa using h

/-- **The Shub–Smale theorem when some degree is `0`.** If the polynomial `i` of the system is a
Kostlan polynomial of degree `d i = 0`, then in every set both the mean number of common zeros and
the integral of the Shub–Smale intensity are `0`. Nothing is assumed about the other
polynomials. -/
theorem lintegral_encard_commonZeros_kostlan_of_degree_eq_zero {d : Fin m → ℕ}
    {a : (i : Fin m) → Ω → EuclideanSpace ℝ (MultiIndex m (d i))} {i : Fin m} (hi : d i = 0)
    (ha : HasLaw (a i) (multivariateGaussian 0 (diagonal kostlanWeight)) P)
    (B : Set (EuclideanSpace ℝ (Fin m))) :
    ∫⁻ ω, {t ∈ B | ∀ i, ∑ j, a i ω j * j.monomial t = 0}.encard ∂P =
      ∫⁻ t in B, ENNReal.ofReal (shubSmaleIntensity d t) := by
  simp only [shubSmaleIntensity_eq_zero hi, ENNReal.ofReal_zero, lintegral_zero]
  rw [lintegral_congr_ae (g := fun _ ↦ 0), lintegral_zero]
  filter_upwards [ae_forall_sum_mul_monomial_ne_zero_of_degree_eq_zero hi ha] with ω hω
  simpa [Set.eq_empty_iff_forall_notMem] using fun t _ ↦ ⟨i, hω t⟩

/-- **The Shub–Smale theorem for `m = 0`.** The space `ℝ⁰` is a point, which is a common zero of
the empty system, and both the mean number of common zeros in `B` and the integral of the
intensity over `B` are `1` or `0` according to whether `B` contains it. -/
theorem lintegral_encard_commonZeros_kostlan_fin_zero [IsProbabilityMeasure P] (d : Fin 0 → ℕ)
    (a : (i : Fin 0) → Ω → EuclideanSpace ℝ (MultiIndex 0 (d i)))
    (B : Set (EuclideanSpace ℝ (Fin 0))) :
    ∫⁻ ω, {t ∈ B | ∀ i, ∑ j, a i ω j * j.monomial t = 0}.encard ∂P =
      ∫⁻ t in B, ENNReal.ofReal (shubSmaleIntensity d t) := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp
  · obtain rfl : B = Set.univ := Subsingleton.eq_univ_of_nonempty hB
    simp [volume_eq_one_of_subsingleton Set.univ_nonempty]

end Degenerate

end TauCeti
