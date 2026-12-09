/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.OrnsteinUhlenbeck.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Analysis.SpecialFunctions.Exp.Half
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Mehler's kernel and the reversibility of the Ornstein–Uhlenbeck semigroup

For `t > 0` the Ornstein–Uhlenbeck kernel `ouKernel t x`, the Gaussian law with mean
`e^(-t) • x` and covariance `(1 - e^(-2t)) • 1`, has a density with respect to the standard
Gaussian law `γ`. With `ρ = e^(-t)` and `d` the dimension, this density is Mehler's kernel

  `(1 - ρ²)^(-d/2) * exp (-(ρ² ‖x‖² - 2 ρ ⟪x, y⟫ + ρ² ‖y‖²) / (2 (1 - ρ²)))`,

which is the quotient of the Lebesgue densities of the two Gaussian laws after completing the
square. It is symmetric in `x` and `y`, so for every `t ≥ 0` the kernel satisfies detailed
balance with respect to `γ`. Two consequences follow from detailed balance: the semigroup is
symmetric on `L²(γ)`, and it carries a law `h · γ` to `(P_t h) · γ`.

## Main definitions

* `TauCeti.Probability.mehlerKernel`: Mehler's kernel at time `t`.

## Main statements

* `TauCeti.Probability.ouKernel_apply_eq_withDensity`: for `t > 0`, `ouKernel t x` is the
  standard Gaussian law weighted by `mehlerKernel t x`.
* `TauCeti.Probability.isReversible_ouKernel`: for `t ≥ 0` the Ornstein–Uhlenbeck kernel
  satisfies detailed balance with respect to the standard Gaussian law.
* `TauCeti.Probability.integral_mul_ouSemigroup_comm`: for `t ≥ 0` the semigroup is symmetric on
  `L²(γ)`, `∫ f · P_t g dγ = ∫ g · P_t f dγ`.
* `TauCeti.Probability.withDensity_bind_ouKernel`: for `t ≥ 0` and an integrable `h ≥ 0`, the
  law `h · γ` moves to `(P_t h) · γ`.

## References

* R. van Handel, *Probability in High Dimension*, APC 550 lecture notes, Princeton University
  (2016), Lemma 2.22 and Example 8.13.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- Mehler's kernel at time `t`: with `ρ = e^(-t)` and `d` the dimension,
`(1 - ρ²)^(-d/2) * exp (-(ρ² ‖x‖² - 2 ρ ⟪x, y⟫ + ρ² ‖y‖²) / (2 (1 - ρ²)))`. For `t > 0` it is the
density of `ouKernel t x` with respect to the standard Gaussian law
(`TauCeti.Probability.ouKernel_apply_eq_withDensity`). -/
noncomputable def mehlerKernel (t : ℝ) (x y : EuclideanSpace ℝ ι) : ℝ :=
  (1 - Real.exp (-2 * t)) ^ (-(Fintype.card ι : ℝ) / 2) *
    Real.exp (-(Real.exp (-2 * t) * ‖x‖ ^ 2 - 2 * Real.exp (-t) * ⟪x, y⟫ +
      Real.exp (-2 * t) * ‖y‖ ^ 2) / (2 * (1 - Real.exp (-2 * t))))

/-- The defining formula of Mehler's kernel. -/
theorem mehlerKernel_def (t : ℝ) (x y : EuclideanSpace ℝ ι) :
    mehlerKernel t x y = (1 - Real.exp (-2 * t)) ^ (-(Fintype.card ι : ℝ) / 2) *
      Real.exp (-(Real.exp (-2 * t) * ‖x‖ ^ 2 - 2 * Real.exp (-t) * ⟪x, y⟫ +
        Real.exp (-2 * t) * ‖y‖ ^ 2) / (2 * (1 - Real.exp (-2 * t)))) := (rfl)

/-- Mehler's kernel is symmetric in its two space variables. -/
theorem mehlerKernel_comm (t : ℝ) (x y : EuclideanSpace ℝ ι) :
    mehlerKernel t x y = mehlerKernel t y x := by
  rw [mehlerKernel_def, mehlerKernel_def, real_inner_comm]
  ring_nf

/-- For `t > 0` Mehler's kernel is positive. -/
theorem mehlerKernel_pos {t : ℝ} (ht : 0 < t) (x y : EuclideanSpace ℝ ι) :
    0 < mehlerKernel t x y := by
  have hv : 0 < 1 - Real.exp (-2 * t) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  rw [mehlerKernel_def]
  positivity

/-- Mehler's kernel is jointly continuous in its two space variables. -/
@[fun_prop]
theorem continuous_mehlerKernel (t : ℝ) :
    Continuous fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ mehlerKernel t p.1 p.2 := by
  simp_rw [mehlerKernel_def]
  fun_prop

/-- For `t > 0` the Ornstein–Uhlenbeck kernel at `x` is the standard Gaussian law weighted by
Mehler's kernel `mehlerKernel t x`. -/
theorem ouKernel_apply_eq_withDensity {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ ι) :
    ouKernel t x = (stdGaussian (EuclideanSpace ℝ ι)).withDensity
      fun y ↦ ENNReal.ofReal (mehlerKernel t x y) := by
  have hv : 0 < 1 - Real.exp (-2 * t) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  set σ := √(1 - Real.exp (-2 * t))
  have hσ : σ ≠ 0 := (Real.sqrt_pos.2 hv).ne'
  have hσ2 : σ ^ 2 = 1 - Real.exp (-2 * t) := Real.sq_sqrt hv.le
  have hρ : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
    rw [← Real.sqrt_exp_neg_two_mul, Real.sq_sqrt (Real.exp_pos _).le]
  -- The kernel is the image of `γ` under the scaling by `σ` followed by the translation by
  -- `e^(-t) • x`, so its Lebesgue density is that of `N(e^(-t) • x, σ² • 1)`.
  have hcomp : (fun z ↦ Real.exp (-t) • x + σ • z) =
      (· + Real.exp (-t) • x) ∘ (σ • · : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) := by
    ext1 z
    exact add_comm _ _
  rw [ouKernel_apply_eq_map, hcomp, ← Measure.map_map (measurable_add_const _)
      (measurable_const_smul _), map_smul_stdGaussian_eq_withDensity_norm _ hσ,
    Measure.map_add_right_withDensity, stdGaussian_eq_withDensity_norm,
    ← withDensity_mul volume (by fun_prop) (by fun_prop)]
  refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity)]
  beta_reduce
  congr 1
  -- The Gaussian exponent at `y - e^(-t) • x` splits into the one of `γ` and Mehler's exponent.
  have hexp : -‖y - Real.exp (-t) • x‖ ^ 2 / (2 * σ ^ 2) = -‖y‖ ^ 2 / 2 +
      -(Real.exp (-2 * t) * ‖x‖ ^ 2 - 2 * Real.exp (-t) * ⟪x, y⟫ + Real.exp (-2 * t) * ‖y‖ ^ 2) /
        (2 * (1 - Real.exp (-2 * t))) := by
    rw [norm_sub_sq_real, norm_smul, inner_smul_right, real_inner_comm, mul_pow,
      Real.norm_of_nonneg (Real.exp_pos _).le, hρ, hσ2]
    generalize Real.exp (-2 * t) = a at hv ⊢
    have hv' : 1 - a ≠ 0 := hv.ne'
    field_simp
    ring
  rw [finrank_euclideanSpace, mehlerKernel_def, hexp, Real.exp_add, hσ2,
    Real.mul_rpow (by positivity) hv.le]
  ring

/-- For `t ≥ 0` the Ornstein–Uhlenbeck kernel satisfies detailed balance with respect to the
standard Gaussian law. For `t > 0` this is the symmetry of Mehler's kernel; at `t = 0` the kernel
is the identity. -/
theorem isReversible_ouKernel {t : ℝ} (ht : 0 ≤ t) :
    (ouKernel (ι := ι) t).IsReversible (stdGaussian (EuclideanSpace ℝ ι)) := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [ouKernel_zero]
    exact Kernel.isReversible_id _
  · exact Kernel.isReversible_of_ae_eq_withDensity
      (continuous_mehlerKernel t).measurable.ennreal_ofReal
      (fun x y ↦ by rw [mehlerKernel_comm]) (.of_forall (ouKernel_apply_eq_withDensity ht))

/-- For `t ≥ 0` the Ornstein–Uhlenbeck semigroup is symmetric on `L²` of the standard Gaussian
law: `∫ f · P_t g dγ = ∫ g · P_t f dγ`. -/
theorem integral_mul_ouSemigroup_comm {t : ℝ} (ht : 0 ≤ t) {f g : EuclideanSpace ℝ ι → ℝ}
    (hf : MemLp f 2 (stdGaussian (EuclideanSpace ℝ ι)))
    (hg : MemLp g 2 (stdGaussian (EuclideanSpace ℝ ι))) :
    ∫ x, f x * ouSemigroup t g x ∂stdGaussian (EuclideanSpace ℝ ι) =
      ∫ x, g x * ouSemigroup t f x ∂stdGaussian (EuclideanSpace ℝ ι) := by
  simp only [ouSemigroup_def]
  exact (isReversible_ouKernel ht).integral_mul_integral_comm hf hg

/-- For `t ≥ 0` the Ornstein–Uhlenbeck kernel carries the law `h · γ`, for an integrable `h` that
is almost everywhere nonnegative, to the law `(P_t h) · γ`, where `γ` is the standard Gaussian
law. -/
theorem withDensity_bind_ouKernel {t : ℝ} (ht : 0 ≤ t) {h : EuclideanSpace ℝ ι → ℝ}
    (hh : Integrable h (stdGaussian (EuclideanSpace ℝ ι)))
    (hh0 : 0 ≤ᵐ[stdGaussian (EuclideanSpace ℝ ι)] h) :
    ((stdGaussian (EuclideanSpace ℝ ι)).withDensity fun x ↦ ENNReal.ofReal (h x)).bind
        (ouKernel t) =
      (stdGaussian (EuclideanSpace ℝ ι)).withDensity
        fun x ↦ ENNReal.ofReal (ouSemigroup t h x) := by
  have hinv : (ouKernel t) ∘ₘ stdGaussian (EuclideanSpace ℝ ι) = stdGaussian _ :=
    (invariant_ouKernel ht).def
  -- Replace `h` by a measurable version, which agrees with it on almost every row of the kernel.
  set h' := hh.aestronglyMeasurable.mk h
  have hh' : StronglyMeasurable h' := hh.aestronglyMeasurable.stronglyMeasurable_mk
  have hae : h =ᵐ[stdGaussian (EuclideanSpace ℝ ι)] h' := hh.aestronglyMeasurable.ae_eq_mk
  have hrows : ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ ι), h =ᵐ[ouKernel t x] h' :=
    Measure.ae_ae_of_ae_comp (by rwa [hinv])
  have hrows0 : ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ ι), 0 ≤ᵐ[ouKernel t x] h :=
    Measure.ae_ae_of_ae_comp (by rwa [hinv])
  have hint : ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ ι), Integrable h (ouKernel t x) :=
    ((Measure.integrable_comp_iff (by rw [hinv]; exact hh.aestronglyMeasurable)).1
      (by rwa [hinv])).1
  have hae' : (fun x ↦ ENNReal.ofReal (h x)) =ᵐ[stdGaussian (EuclideanSpace ℝ ι)]
      fun x ↦ ENNReal.ofReal (h' x) := hae.mono fun x hx ↦ by simp only [hx]
  rw [withDensity_congr_ae hae',
    (isReversible_ouKernel ht).withDensity_bind hh'.measurable.ennreal_ofReal]
  refine withDensity_congr_ae ?_
  filter_upwards [hrows, hrows0, hint] with x hx hx0 hxi
  rw [ouSemigroup_def, ofReal_integral_eq_lintegral_ofReal hxi hx0]
  exact lintegral_congr_ae (hx.mono fun y hy ↦ by simp only [hy])

end TauCeti.Probability
