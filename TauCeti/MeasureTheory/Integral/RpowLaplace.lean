/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Integral.Lebesgue.InvIoi
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Prod.Marginal

/-!
# Negative powers as Gamma mixtures of exponentials

For `-1 < α` and `0 < x`, Euler's integral gives
`x ^ (-(α + 1)) = Γ(α + 1)⁻¹ * ∫ s in Ioi 0, s ^ α * exp (-(x * s))`.
Substituting this into a power-weighted half-line integral and exchanging the two integrals
turns it into a power-weighted integral of the Laplace transform of the integrand:

`∫ x in Ioi 0, x ^ (-(α + 1)) • g x =
  Γ(α + 1)⁻¹ • ∫ s in Ioi 0, s ^ α • ∫ x in Ioi 0, exp (-(x * s)) • g x`.

The only hypothesis is integrability of the left-hand integrand, which by Tonelli's theorem
is exactly the absolute integrability needed for Fubini's theorem. This reduces singular
power-law integrals, such as the compensated integrals against stable Lévy measures, to
integrals of rational Laplace transforms. For the sine-compensated kernel
`exp (i t x) - 1 - i t sin x` and its real counterpart `exp (-a * x) - 1 + a * sin x`,
these Laplace transforms are computed explicitly.

The substitution `t ↦ 1 / t` turns Euler's integral into
`∫ t in Ioi 0, t ^ (-(a + 1)) * exp (-(r / t)) = (1 / r) ^ a * Γ(a)` for `0 < a` and `0 < r`, the
normalization of the inverse-gamma density; averaging Gaussians `exp (-π ‖z‖² / t)` in the scale
`t` against such powers produces the kernels `‖z‖ ^ (-2a)` of the Riesz potentials and transforms.

## Main results

* `TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi`: the integrand of Euler's integral
  `∫ t in Ioi 0, t ^ (a - 1) * exp (-(r * t))` is integrable, and
  `TauCeti.lintegral_rpow_mul_exp_neg_mul_Ioi` evaluates it as a lower integral, for every `r`.
* `TauCeti.integral_inv_sqrt_mul_exp_neg_mul_Ioi`: the Laplace transform `√(π / c)` of
  `x ^ (-1/2)`.
* `TauCeti.integral_rpow_mul_exp_neg_div_Ioi`, `TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi`:
  Euler's integral in the inverted variable, and `TauCeti.lintegral_rpow_mul_exp_neg_div_Ioi` its
  form as a lower integral, valid for every `r`.
* `TauCeti.integral_rpow_mul_exp_neg_pi_mul_Ioi`, `TauCeti.integral_rpow_mul_exp_neg_pi_div_Ioi`:
  the Gaussian averages `π ^ (-s/2) Γ(s/2) r ^ (-s)` of a negative power, in both variables.
* `TauCeti.integrable_rpow_mul_exp_neg_mul_smul_prod`: the joint integrand of the Gamma-mixture
  representation is integrable on the product of two half-lines, so Fubini's theorem applies.
* `TauCeti.integrableOn_rpow_smul_integral_exp_neg_mul_smul`: the power-weighted Laplace
  transform is integrable on the positive half-line.
* `TauCeti.integral_Ioi_rpow_neg_smul`: the exchange identity displayed above.
* `TauCeti.integral_smul_eq_setIntegral_Ioi_integral_smul`: Fubini's theorem for an average
  `k x = ∫₀^∞ K x t dt` of a nonnegative kernel against an integrand on any s-finite measure space.
  `TauCeti.smul_integral_smul_eq_setIntegral_Ioi_integral_smul` is the form for an average `c k x`.
* `TauCeti.integral_Ioi_exp_neg_mul_mul_sin`: the Laplace transform
  `1 / (1 + s ^ 2)` of `sin` on the positive half-line.
* `TauCeti.integral_Ioi_exp_neg_mul_smul_cexp_sub_one_sub_sin`: the Laplace transform
  `(s - i t)⁻¹ - s⁻¹ - i t / (1 + s ^ 2)` of the sine-compensated kernel.
* `TauCeti.integral_Ioi_exp_neg_mul_mul_exp_sub_one_add_sin`: the Laplace transform
  `(s + a)⁻¹ - s⁻¹ + a / (1 + s ^ 2)` of the real sine-compensated kernel.
* `TauCeti.norm_setIntegral_Ioc_exp_neg_mul_smul_le`: Euler's integral bounds the Laplace
  integral over `(0, δ]` of a function with `‖G t‖ ≤ K t ^ (s - 1)` there by `K Γ(s) x ^ (-s)`.
* `TauCeti.integral_rpow_mul_exp_neg_le`, `TauCeti.integral_sub_rpow_mul_exp_neg_le`: the
  special case `∫₀ᵗ u ^ (-α) exp (-x u) du ≤ (1 / x) ^ (1 - α) Γ(1 - α)` for `α < 1`, and its
  reflection by `u = t - s`.
* `TauCeti.lintegral_ofReal_rpow_mul_exp_neg_mul_Ioi`: Euler's Gamma integral as a lower Lebesgue
  integral over `(0, ∞)`.
* `TauCeti.lintegral_ofReal_inv_add_rpow_of_integral_exp_eq`: on any s-finite measure space where
  `∫ exp (-t * q x) ∂ν = C * t ^ (-a)` for `t > 0`, the lower Lebesgue integral of
  `(c + q x)⁻¹ ^ s` equals `C / Γ(s) * ((1 / c) ^ (s - a) * Γ(s - a))`.
-/

public section

noncomputable section

open MeasureTheory Real Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ} {g : ℝ → E}

/-- Euler's integral in the form used to write `x ^ (-(α + 1))` as a Gamma mixture of
exponentials. -/
private lemma integral_rpow_mul_exp_neg_mul_Ioi_eq (hα : -1 < α) {x : ℝ} (hx : 0 < x) :
    ∫ s in Ioi (0 : ℝ), s ^ α * exp (-(x * s)) = x ^ (-(α + 1)) * Gamma (α + 1) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := α + 1) (by linarith) hx
  rwa [add_sub_cancel_right, one_div, inv_rpow hx.le, ← rpow_neg hx.le] at h

/-- The integrand `t ^ (a - 1) exp (-r t)` of Euler's integral is integrable on the positive
half-line for `0 < a` and `0 < r`. -/
theorem integrableOn_rpow_mul_exp_neg_mul_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * exp (-(r * t))) (Ioi 0) := by
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a - 1) (by linarith)
    one_pos hr).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp [neg_mul]

/-- **Euler's integral** as a lower integral: `∫⁻₀^∞ t ^ (a - 1) exp (-r t) dt = Γ(a) r ^ (-a)` for
`0 < a`, with `r ^ (-a)` computed in `ℝ≥0∞`. For `r ≤ 0` both sides are `∞`. -/
theorem lintegral_rpow_mul_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) (r : ℝ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 1) * exp (-(r * t))) =
      ENNReal.ofReal (Gamma a) * ENNReal.ofReal r ^ (-a) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ENNReal.ofReal_eq_zero.2 hr, ENNReal.zero_rpow_of_neg (neg_lt_zero.2 ha),
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (Gamma_pos_of_pos ha)).ne', eq_top_iff,
      ← lintegral_ofReal_rpow_Ioi (a - 1)]
    refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) ↦ ENNReal.ofReal_le_ofReal ?_
    exact le_mul_of_one_le_right (rpow_nonneg ht.le _)
      (one_le_exp (neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg hr ht.le)))
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_rpow_mul_exp_neg_mul_Ioi ha hr),
    integral_rpow_mul_exp_neg_mul_Ioi ha hr, ENNReal.ofReal_rpow_of_pos hr,
    ← ENNReal.ofReal_mul (Gamma_pos_of_pos ha).le, one_div, inv_rpow hr.le, rpow_neg hr.le,
    mul_comm _ (Gamma a)]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  positivity

/-- **The Laplace transform of `x ^ (-1/2)`**: `∫₀^∞ (√x)⁻¹ exp (-c x) dx = √(π / c)`. For `c ≤ 0`
both sides vanish, the left one because its integrand is not integrable. -/
theorem integral_inv_sqrt_mul_exp_neg_mul_Ioi (c : ℝ) :
    ∫ x in Ioi (0 : ℝ), (√x)⁻¹ * exp (-(c * x)) = √(π / c) := by
  rcases le_or_gt c 0 with hc | hc
  · rw [sqrt_eq_zero_of_nonpos (div_nonpos_of_nonneg_of_nonpos pi_pos.le hc)]
    refine integral_undef fun h ↦ not_integrableOn_Ioi_rpow (-1 / 2) ?_
    refine h.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [← inv_sqrt_eq_rpow, norm_of_nonneg (by positivity)]
    exact le_mul_of_one_le_right (by positivity) (one_le_exp (by nlinarith))
  · have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (by norm_num) hc
    rw [Gamma_one_half_eq, ← sqrt_eq_rpow, ← sqrt_mul (by positivity), one_div_mul_eq_div] at h
    rw [← h]
    norm_num [inv_sqrt_eq_rpow]

/-- The substitution `t ↦ t⁻¹` turns the integrand `t ^ (a - 1) exp (-r t)` of Euler's integral,
multiplied by the Jacobian `t⁻²`, into `t ^ (-(a + 1)) exp (-r / t)`. -/
private lemma abs_neg_mul_rpow_smul_rpow_mul_exp_neg_mul {a r t : ℝ} (ht : 0 < t) :
    (|-1| * t ^ (-1 - 1 : ℝ)) • ((t ^ (-1 : ℝ)) ^ (a - 1) * exp (-(r * t ^ (-1 : ℝ)))) =
      t ^ (-(a + 1)) * exp (-(r / t)) := by
  simp only [smul_eq_mul, abs_neg, abs_one, one_mul, rpow_neg_one]
  rw [inv_rpow ht.le, ← rpow_neg ht.le, div_eq_mul_inv, ← mul_assoc, ← rpow_add ht]
  ring_nf

/-- **Euler's integral in the inverted variable**:
`∫₀^∞ t ^ (-(a + 1)) exp (-r / t) dt = (1 / r) ^ a Γ(a)` for `0 < a` and `0 < r`, by the
substitution `t ↦ 1 / t` in `Real.integral_rpow_mul_exp_neg_mul_Ioi`. -/
theorem integral_rpow_mul_exp_neg_div_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), t ^ (-(a + 1)) * exp (-(r / t)) = (1 / r) ^ a * Gamma a := by
  rw [← integral_rpow_mul_exp_neg_mul_Ioi ha hr,
    ← integral_comp_rpow_Ioi (fun t ↦ t ^ (a - 1) * exp (-(r * t))) (p := -1) (by norm_num)]
  exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦
    (abs_neg_mul_rpow_smul_rpow_mul_exp_neg_mul ht).symm

/-- The integrand `t ^ (-(a + 1)) exp (-r / t)` of Euler's integral in the inverted variable is
integrable on the positive half-line for `0 < a` and `0 < r`. -/
theorem integrableOn_rpow_mul_exp_neg_div_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-(a + 1)) * exp (-(r / t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_Ioi ha hr
  rw [← integrableOn_Ioi_comp_rpow_iff _ (p := -1) (by norm_num)] at h
  exact h.congr_fun (fun t (ht : 0 < t) ↦ abs_neg_mul_rpow_smul_rpow_mul_exp_neg_mul ht)
    measurableSet_Ioi

/-- **Euler's integral in the inverted variable**, as a lower integral:
`∫⁻₀^∞ t ^ (-(a + 1)) exp (-r / t) dt = Γ(a) r ^ (-a)` for `0 < a`, with `r ^ (-a)` computed in
`ℝ≥0∞`. For `r ≤ 0` both sides are `∞`. -/
theorem lintegral_rpow_mul_exp_neg_div_Ioi {a : ℝ} (ha : 0 < a) (r : ℝ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-(a + 1)) * exp (-(r / t))) =
      ENNReal.ofReal (Gamma a) * ENNReal.ofReal r ^ (-a) := by
  have h := setLIntegral_Ioi_comp_inv
    fun x ↦ ENNReal.ofReal (x ^ (-(a - 1)) * exp (-(r / x)))
  rw [← lintegral_rpow_mul_exp_neg_mul_Ioi ha r]
  refine (setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_).trans
    (h.symm.trans (setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_))
  · rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← rpow_two, ← rpow_neg ht.le,
      ← rpow_add ht]
    ring_nf
  · simp only [inv_rpow ht.le, rpow_neg ht.le, inv_inv, div_inv_eq_mul]

/-- The negative power `(1 / (π r²)) ^ a` produced by Euler's integral at the scale `π r²` is
`π ^ (-a) r ^ (-2a)`. -/
private theorem one_div_pi_mul_sq_rpow {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    (1 / (π * r ^ 2)) ^ a = π ^ (-a) * r ^ (-(2 * a)) := by
  rw [one_div, inv_rpow (by positivity), mul_rpow pi_pos.le (by positivity), ← rpow_natCast,
    ← rpow_mul hr, mul_inv, ← rpow_neg pi_pos.le, ← rpow_neg hr]
  norm_num

/-- **The Gaussian average of a negative power**: for `0 < s` and `0 ≤ r`,
`∫₀^∞ t ^ (s/2 - 1) exp (-π r² t) dt = π ^ (-s/2) Γ(s/2) r ^ (-s)`. At `r = 0` both sides vanish,
the left one because its integrand is not integrable. -/
theorem integral_rpow_mul_exp_neg_pi_mul_Ioi {s : ℝ} (hs : 0 < s) {r : ℝ} (hr : 0 ≤ r) :
    ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * exp (-(π * r ^ 2 * t)) =
      π ^ (-(s / 2)) * Gamma (s / 2) * r ^ (-s) := by
  rcases hr.eq_or_lt with rfl | hr
  · simpa [zero_rpow (neg_ne_zero.2 hs.ne')] using integral_undef (not_integrableOn_Ioi_rpow _)
  rw [integral_rpow_mul_exp_neg_mul_Ioi (by positivity) (by positivity),
    one_div_pi_mul_sq_rpow hr.le]
  ring_nf

/-- **The Gaussian average of a negative power in the inverted variable**: for `0 < α` and
`0 ≤ r`, `∫₀^∞ t ^ (-(α/2 + 1)) exp (-π r² / t) dt = π ^ (-α/2) Γ(α/2) r ^ (-α)`. At `r = 0`
both sides vanish, the left one because its integrand is not integrable. -/
theorem integral_rpow_mul_exp_neg_pi_div_Ioi {α : ℝ} (hα : 0 < α) {r : ℝ} (hr : 0 ≤ r) :
    ∫ t in Ioi (0 : ℝ), t ^ (-(α / 2 + 1)) * exp (-(π * r ^ 2 / t)) =
      π ^ (-(α / 2)) * Gamma (α / 2) * r ^ (-α) := by
  rcases hr.eq_or_lt with rfl | hr
  · simpa [zero_rpow (neg_ne_zero.2 hα.ne')] using integral_undef (not_integrableOn_Ioi_rpow _)
  rw [integral_rpow_mul_exp_neg_div_Ioi (by positivity) (by positivity),
    one_div_pi_mul_sq_rpow hr.le]
  ring_nf

/-- The joint integrand `(x, s) ↦ s ^ α exp (-x s) • g x` of the Gamma-mixture representation is
integrable on the product of two positive half-lines whenever `x ↦ x ^ (-(α + 1)) • g x` is
integrable on the positive half-line. -/
theorem integrable_rpow_mul_exp_neg_mul_smul_prod (hα : -1 < α)
    (hint : IntegrableOn (fun x ↦ x ^ (-(α + 1)) • g x) (Ioi 0)) :
    Integrable (Function.uncurry fun x s : ℝ ↦ (s ^ α * exp (-(x * s))) • g x)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hK : Measurable (Function.uncurry fun x s : ℝ ↦ s ^ α * exp (-(x * s))) := by fun_prop
  have hi : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      IntegrableOn (fun s ↦ s ^ α * exp (-(x * s))) (Ioi 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    simpa only [IntegrableOn, add_sub_cancel_right] using
      integrableOn_rpow_mul_exp_neg_mul_Ioi (a := α + 1) (by linarith) hx
  refine hK.aestronglyMeasurable.integrable_uncurry_smul_of_integrable_integral_smul
    (hi.mono fun _ hx _ ↦ hx) ?_ ?_
  · filter_upwards [hi] with x hx _
    refine (abs_integral_eq_integral_abs_iff hx).mpr (.inl ?_)
    exact ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : 0 < s) ↦ by positivity
  · refine (hint.smul (Gamma (α + 1))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [Pi.smul_apply, integral_rpow_mul_exp_neg_mul_Ioi_eq hα hx, smul_smul, mul_comm]

/-- The power-weighted Laplace transform `s ↦ s ^ α • ∫ x in Ioi 0, exp (-(x * s)) • g x` is
integrable on the positive half-line whenever `x ↦ x ^ (-(α + 1)) • g x` is. -/
theorem integrableOn_rpow_smul_integral_exp_neg_mul_smul (hα : -1 < α)
    (hint : IntegrableOn (fun x ↦ x ^ (-(α + 1)) • g x) (Ioi 0)) :
    IntegrableOn (fun s ↦ s ^ α • ∫ x in Ioi (0 : ℝ), exp (-(x * s)) • g x) (Ioi 0) := by
  refine (integrable_rpow_mul_exp_neg_mul_smul_prod hα hint).integral_prod_right.congr ?_
  filter_upwards with s
  simp only [Function.uncurry_apply_pair, mul_smul, integral_smul]

/-- **Negative powers as Gamma mixtures of exponentials.** For `-1 < α`, a power-weighted
half-line integral is a power-weighted integral of Laplace transforms:
`∫ x in Ioi 0, x ^ (-(α + 1)) • g x =
  Γ(α + 1)⁻¹ • ∫ s in Ioi 0, s ^ α • ∫ x in Ioi 0, exp (-(x * s)) • g x`. -/
theorem integral_Ioi_rpow_neg_smul (hα : -1 < α)
    (hint : IntegrableOn (fun x ↦ x ^ (-(α + 1)) • g x) (Ioi 0)) :
    ∫ x in Ioi (0 : ℝ), x ^ (-(α + 1)) • g x =
      (Gamma (α + 1))⁻¹ •
        ∫ s in Ioi (0 : ℝ), s ^ α • ∫ x in Ioi (0 : ℝ), exp (-(x * s)) • g x := by
  have hΓ : 0 < Gamma (α + 1) := Gamma_pos_of_pos (by linarith)
  calc
    _ = ∫ x in Ioi (0 : ℝ), (Gamma (α + 1))⁻¹ •
          (∫ s in Ioi (0 : ℝ), s ^ α * exp (-(x * s))) • g x := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      rw [integral_rpow_mul_exp_neg_mul_Ioi_eq hα hx, smul_smul]
      congr 1
      field_simp
    _ = (Gamma (α + 1))⁻¹ • ∫ s in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ),
          (s ^ α * exp (-(x * s))) • g x := by
      rw [integral_smul]
      congr 1
      exact Integrable.integral_smul_eq_integral_integral_smul
        (K := fun x s ↦ s ^ α * exp (-(x * s))) (f := g)
        (integrable_rpow_mul_exp_neg_mul_smul_prod hα hint)
    _ = _ := by
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      simp only [mul_smul, integral_smul]

/-- **Fubini's theorem for a half-line average.** Let `K x t ≥ 0` be a jointly measurable kernel
such that, for almost every `x`, `K x` is integrable on `(0, ∞)` with average
`∫₀^∞ K x t dt = k x`. If `k • f` is integrable, then
`∫ k x • f x dx = ∫₀^∞ ∫ K x t • f x dx dt`. -/
theorem integral_smul_eq_setIntegral_Ioi_integral_smul {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {K : X → ℝ → ℝ} {k : X → ℝ} {f : X → E}
    (hK : Measurable (Function.uncurry K)) (hK₀ : ∀ x, ∀ t ∈ Ioi (0 : ℝ), 0 ≤ K x t)
    (hKint : ∀ᵐ x ∂μ, IntegrableOn (K x) (Ioi 0))
    (hKk : ∀ᵐ x ∂μ, ∫ t in Ioi (0 : ℝ), K x t = k x)
    (hkf : Integrable (fun x ↦ k x • f x) μ) :
    ∫ x, k x • f x ∂μ = ∫ t in Ioi (0 : ℝ), ∫ x, K x t • f x ∂μ := by
  have he : (fun x ↦ k x • f x) =ᵐ[μ] fun x ↦ (∫ t in Ioi (0 : ℝ), K x t) • f x :=
    hKk.mono fun x hx ↦ congrArg (· • f x) hx.symm
  refine (integral_congr_ae he).trans ?_
  refine hK.aestronglyMeasurable.integral_smul_eq_integral_integral_smul
    (hKint.mono fun _ hx _ ↦ hx) ?_ (hkf.congr he)
  exact hKint.mono fun x hx _ ↦ (abs_integral_eq_integral_abs_iff hx).mpr
    (.inl (ae_restrict_of_forall_mem measurableSet_Ioi (hK₀ x)))

/-- **Fubini's theorem for a half-line average, with a constant.** The form of
`TauCeti.integral_smul_eq_setIntegral_Ioi_integral_smul` for a kernel `K x` with average
`∫₀^∞ K x t dt = c k x`, as for the Gaussian averages of a power: if `k • f` is integrable, then
`c ∫ k x • f x dx = ∫₀^∞ ∫ K x t • f x dx dt`. -/
theorem smul_integral_smul_eq_setIntegral_Ioi_integral_smul {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {K : X → ℝ → ℝ} {k : X → ℝ} {c : ℝ} {f : X → E}
    (hK : Measurable (Function.uncurry K)) (hK₀ : ∀ x, ∀ t ∈ Ioi (0 : ℝ), 0 ≤ K x t)
    (hKint : ∀ᵐ x ∂μ, IntegrableOn (K x) (Ioi 0))
    (hKk : ∀ᵐ x ∂μ, ∫ t in Ioi (0 : ℝ), K x t = c * k x)
    (hkf : Integrable (fun x ↦ k x • f x) μ) :
    c • ∫ x, k x • f x ∂μ = ∫ t in Ioi (0 : ℝ), ∫ x, K x t • f x ∂μ := by
  rw [← integral_smul]
  simp_rw [smul_smul]
  refine integral_smul_eq_setIntegral_Ioi_integral_smul hK hK₀ hKint hKk ?_
  simpa only [Pi.smul_def, smul_smul] using hkf.smul c

/-- **The Laplace transform of sine.** For `0 < s`, the Laplace transform of `sin` on the
positive half-line is `1 / (1 + s ^ 2)`. -/
theorem integral_Ioi_exp_neg_mul_mul_sin {s : ℝ} (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), exp (-(x * s)) * sin x = 1 / (1 + s ^ 2) := by
  let a : ℂ := -s + Complex.I
  have ha : a.re < 0 := by simpa [a] using hs
  have hint := integrableOn_exp_mul_complex_Ioi ha 0
  calc
    ∫ x in Ioi (0 : ℝ), exp (-(x * s)) * sin x =
        ∫ x in Ioi (0 : ℝ), (Complex.exp (a * x)).im := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [Complex.exp_im]
      simp [a, mul_comm]
    _ = (∫ x in Ioi (0 : ℝ), Complex.exp (a * x)).im := integral_im hint
    _ = 1 / (1 + s ^ 2) := by
      have hre : a.re = -s := by simp [a]
      have him : a.im = 1 := by simp [a]
      rw [integral_exp_mul_complex_Ioi ha 0, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        Complex.div_im]
      simp only [hre, him, Complex.neg_im, Complex.one_im, Complex.neg_re, Complex.one_re,
        neg_one_mul, Complex.normSq_apply]
      field_simp [show s ^ 2 + 1 ≠ 0 by positivity]
      ring

/-- **The Laplace transform of the sine-compensated kernel.** For `0 < s`, the kernel
`x ↦ exp (i t x) - 1 - i t sin x` has Laplace transform
`(s - i t)⁻¹ - s⁻¹ - i t / (1 + s ^ 2)` on the positive half-line, written here through its real
and imaginary parts. -/
theorem integral_Ioi_exp_neg_mul_smul_cexp_sub_one_sub_sin {s : ℝ} (hs : 0 < s) (t : ℝ) :
    ∫ x in Ioi (0 : ℝ), exp (-(x * s)) • (Complex.exp ((t * x : ℝ) * Complex.I) - 1 -
      (t * sin x : ℝ) * Complex.I) =
      ((s / (s ^ 2 + t ^ 2) - s⁻¹ : ℝ) : ℂ) +
        ((t / (s ^ 2 + t ^ 2) - t / (1 + s ^ 2) : ℝ) : ℂ) * Complex.I := by
  have hI (a : ℂ) (ha : a.re < 0) : ∫ x in Ioi (0 : ℝ), Complex.exp (a * x) = -1 / a := by
    simpa using integral_exp_mul_complex_Ioi ha 0
  have hint (a : ℂ) (ha : a.re < 0) :
      IntegrableOn (fun x : ℝ ↦ Complex.exp (a * x)) (Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi ha 0
  have h1 : (-s + t * Complex.I : ℂ).re < 0 := by simpa using hs
  have h2 : (-s : ℂ).re < 0 := by simpa using hs
  have h3 : (-s + Complex.I : ℂ).re < 0 := by simpa using hs
  have h4 : (-s - Complex.I : ℂ).re < 0 := by simpa using hs
  calc
    _ = ∫ x in Ioi (0 : ℝ), (Complex.exp ((-s + t * Complex.I) * x) -
          Complex.exp ((-s : ℂ) * x)) - (t / 2 : ℂ) * (Complex.exp ((-s + Complex.I) * x) -
          Complex.exp ((-s - Complex.I) * x)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      simp only [Complex.real_smul, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_sin, Complex.sin, add_mul, sub_mul, neg_mul, Complex.exp_add,
        Complex.exp_sub, Complex.exp_neg]
      ring_nf
      simp only [Complex.I_sq]
      ring
    _ = _ := by
      rw [integral_sub ((hint _ h1).sub' (hint _ h2)) (((hint _ h3).sub' (hint _ h4)).const_mul _),
        integral_sub (hint _ h1) (hint _ h2), integral_const_mul,
        integral_sub (hint _ h3) (hint _ h4), hI _ h1, hI _ h2, hI _ h3, hI _ h4]
      have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      have hst : (s : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by
        exact_mod_cast (by positivity : s ^ 2 + t ^ 2 ≠ 0)
      have hs1 : 1 + (s : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by positivity : 1 + s ^ 2 ≠ 0)
      have e1 : (-s + t * Complex.I : ℂ) ≠ 0 := by
        intro h; simpa [hs.ne'] using congrArg Complex.re h
      have e3 : (-s + Complex.I : ℂ) ≠ 0 := by
        intro h; simpa [hs.ne'] using congrArg Complex.re h
      have e4 : (-s - Complex.I : ℂ) ≠ 0 := by
        intro h; simpa [hs.ne'] using congrArg Complex.re h
      push_cast
      field_simp
      ring_nf
      simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]
      ring

/-- The Laplace transform of the real sine-compensated exponential kernel, for
`0 < s` and `0 < s + a`. -/
theorem integral_Ioi_exp_neg_mul_mul_exp_sub_one_add_sin {s a : ℝ}
    (hs : 0 < s) (ha : 0 < s + a) :
    ∫ x in Ioi (0 : ℝ), exp (-(x * s)) * (exp (-a * x) - 1 + a * sin x) =
      (s + a)⁻¹ - s⁻¹ + a / (1 + s ^ 2) := by
  have hC : (-s + Complex.I : ℂ).re < 0 := by simpa using hs
  have hformC (x : ℝ) : (Complex.exp ((-s + Complex.I) * x)).im =
      exp (-s * x) * sin x := by simp [Complex.exp_im]
  have hi : IntegrableOn (fun x : ℝ ↦ exp (-s * x) * sin x) (Ioi 0) := by
    simpa only [RCLike.im_to_complex, hformC] using
      (integrableOn_exp_mul_complex_Ioi hC 0).im
  have heq : ∫ x in Ioi (0 : ℝ), exp (-s * x) * sin x = (1 + s ^ 2)⁻¹ := by
    have h := congrArg Complex.im (integral_exp_mul_complex_Ioi hC 0)
    rw [← RCLike.im_to_complex, ← integral_im (integrableOn_exp_mul_complex_Ioi hC 0)] at h
    simp only [RCLike.im_to_complex, hformC] at h
    simpa [Complex.div_im, Complex.normSq_apply, pow_two, div_eq_mul_inv, add_comm] using h
  have hexp := integrableOn_exp_mul_Ioi (a := -(s + a)) (by linarith) 0
  have hbase := integrableOn_exp_mul_Ioi (a := -s) (by linarith) 0
  have hform (x : ℝ) : exp (-(x * s)) * (exp (-a * x) - 1 + a * sin x) =
      exp (-(s + a) * x) - exp (-s * x) + a * (exp (-s * x) * sin x) := by
    have he : -(x * s) + -a * x = -(s + a) * x := by ring
    rw [mul_add, mul_sub, ← exp_add, he]
    simp only [neg_mul, mul_comm x s]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ hform x),
    integral_add (hexp.sub' hbase) (hi.const_mul a), integral_sub hexp hbase,
    integral_const_mul, integral_exp_mul_Ioi (by linarith : -(s + a) < 0) 0,
    integral_exp_mul_Ioi (by linarith : -s < 0) 0, heq]
  simp only [mul_zero, exp_zero, neg_div, div_neg, one_div, neg_neg]
  ring

/-- The part of a Laplace integral near `0`: if `‖G t‖ ≤ K t^{s-1}` on `(0, δ]` with `s > 0` and
`K ≥ 0`, then
`‖∫₀^δ e^{-xt} G(t) dt‖ ≤ K Γ(s) x^{-s}` for every `x > 0`. -/
theorem norm_setIntegral_Ioc_exp_neg_mul_smul_le {G : ℝ → E} {s x K δ : ℝ} (hs : 0 < s)
    (hx : 0 < x) (hK : 0 ≤ K) (hGb : ∀ t ∈ Ioc 0 δ, ‖G t‖ ≤ K * t ^ (s - 1)) :
    ‖∫ t in Ioc 0 δ, Real.exp (-x * t) • G t‖ ≤ K * Real.Gamma s * x ^ (-s) := by
  have hint : IntegrableOn (fun t : ℝ => t ^ (s - 1) * Real.exp (-(x * t))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_Ioi hs hx
  calc ‖∫ t in Ioc 0 δ, Real.exp (-x * t) • G t‖
      ≤ ∫ t in Ioc 0 δ, K * (t ^ (s - 1) * Real.exp (-(x * t))) := by
        refine norm_integral_le_of_norm_le ((hint.mono_set Ioc_subset_Ioi_self).const_mul K) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul, mul_comm,
          ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hGb t ht) (Real.exp_pos _).le
    _ ≤ ∫ t in Ioi 0, K * (t ^ (s - 1) * Real.exp (-(x * t))) := by
        refine setIntegral_mono_set (hint.const_mul K) ?_
          (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        exact mul_nonneg hK (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)
    _ = K * Real.Gamma s * x ^ (-s) := by
        rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi_eq (by linarith) hx,
          sub_add_cancel]
        ring

/-- For `α < 1`, `x > 0` and `t ≥ 0`,
`∫₀ᵗ u ^ (-α) exp (-x u) du ≤ (1 / x) ^ (1 - α) Γ(1 - α)`, by Euler's integral
(`TauCeti.norm_setIntegral_Ioc_exp_neg_mul_smul_le` with `G u = u ^ (-α)`). -/
theorem integral_rpow_mul_exp_neg_le (hα : α < 1) {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    ∫ u in (0 : ℝ)..t, u ^ (-α) * Real.exp (-(x * u)) ≤
      (1 / x) ^ (1 - α) * Real.Gamma (1 - α) := by
  have h := norm_setIntegral_Ioc_exp_neg_mul_smul_le (G := fun u : ℝ ↦ u ^ (-α)) (K := 1)
    (δ := t) (sub_pos.2 hα) hx zero_le_one fun u hu ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hu.1.le _), one_mul, sub_sub_cancel_left]
  rw [one_mul, Real.rpow_neg hx.le, ← Real.inv_rpow hx.le, ← one_div, mul_comm] at h
  rw [intervalIntegral.integral_of_le ht]
  refine le_trans (le_of_eq ?_) ((Real.le_norm_self _).trans h)
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
  rw [smul_eq_mul, neg_mul, mul_comm]

/-- For `α < 1`, `x > 0` and `t ≥ 0`,
`∫₀ᵗ (t - s) ^ (-α) exp (-x (t - s)) ds ≤ (1 / x) ^ (1 - α) Γ(1 - α)`: the bound
`TauCeti.integral_rpow_mul_exp_neg_le` after the substitution `u = t - s`. -/
theorem integral_sub_rpow_mul_exp_neg_le (hα : α < 1) {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, (t - s) ^ (-α) * Real.exp (-(x * (t - s))) ≤
      (1 / x) ^ (1 - α) * Real.Gamma (1 - α) := by
  rw [intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (-α) * Real.exp (-(x * u))) t,
    sub_self, sub_zero]
  exact integral_rpow_mul_exp_neg_le hα hx ht

/-- Euler's Gamma integral as a lower Lebesgue integral: for `0 < b` and `0 < r`,
`∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (b - 1) * exp (-(r * t))) = ENNReal.ofReal ((1 / r) ^ b * Γ b)`.

Adapted from `New.lintegral_const_mul_rpow_mul_exp_neg_mul_Ioi` in
`grh/src/Lib/General/Measure/HaarNormalisation.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem lintegral_ofReal_rpow_mul_exp_neg_mul_Ioi {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (t ^ (b - 1) * Real.exp (-(r * t))) =
      ENNReal.ofReal ((1 / r) ^ b * Real.Gamma b) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_rpow_mul_exp_neg_mul_Ioi hb hr)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ by positivity),
    Real.integral_rpow_mul_exp_neg_mul_Ioi hb hr]

/-- Let `ν` be an s-finite measure on `V` and `q : V → ℝ` an a.e.-measurable, a.e.-nonnegative
function whose Laplace transform satisfies `∫ x, exp (-t * q x) ∂ν = C * t ^ (-a)` for all
`t > 0` with `0 < C`. Then for `0 < c`, `0 < s`, and `a < s`,
`∫⁻ x, ENNReal.ofReal ((c + q x)⁻¹ ^ s) ∂ν =
  ENNReal.ofReal (C / Γ(s) * ((1 / c) ^ (s - a) * Γ(s - a)))`.

Adapted from `New.lintegral_inv_add_rpow` in
`grh/src/Lib/General/Measure/HaarNormalisation.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem lintegral_ofReal_inv_add_rpow_of_integral_exp_eq {V : Type*} [MeasurableSpace V]
    {ν : Measure V} [SFinite ν] {q : V → ℝ} {C a s c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hs : 0 < s) (ha : a < s) (hq_nonneg : ∀ᵐ x ∂ν, 0 ≤ q x) (hq : AEMeasurable q ν)
    (hgauss : ∀ t : ℝ, 0 < t → ∫ x : V, Real.exp (-t * q x) ∂ν = C * t ^ (-a)) :
    ∫⁻ x : V, ENNReal.ofReal ((c + q x)⁻¹ ^ s) ∂ν =
      ENNReal.ofReal (C / Real.Gamma s * ((1 / c) ^ (s - a) * Real.Gamma (s - a))) := by
  let F (x : V) (t : ℝ) : ℝ := (Real.Gamma s)⁻¹ * (t ^ (s - 1) * Real.exp (-((c + q x) * t)))
  have hΓs : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
  -- Pointwise: Euler's Gamma integral at rate `c + q x` gives the mixture identity.
  have h_point : ∀ᵐ x ∂ν,
      ENNReal.ofReal ((c + q x)⁻¹ ^ s) = ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (F x t) := by
    filter_upwards [hq_nonneg] with x hx
    simp_rw [F, ENNReal.ofReal_mul (inv_nonneg.mpr hΓs.le)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_ofReal_rpow_mul_exp_neg_mul_Ioi hs (add_pos_of_pos_of_nonneg hc hx),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hΓs.le)]
    congr 1
    field_simp
  -- Slice: integrating the kernel over `x` uses the Laplace-transform hypothesis.
  have h_slice : ∀ t ∈ Ioi (0 : ℝ), ∫⁻ x : V, ENNReal.ofReal (F x t) ∂ν =
      ENNReal.ofReal (C / Real.Gamma s * (t ^ (s - a - 1) * Real.exp (-(c * t)))) := by
    intro t (ht : 0 < t)
    have h_split (x : V) :
        F x t = ((Real.Gamma s)⁻¹ * t ^ (s - 1) * Real.exp (-(c * t))) * Real.exp (-t * q x) := by
      simp only [F, mul_assoc, ← Real.exp_add]
      ring_nf
    have h_int_val : ∫ x : V, F x t ∂ν =
        C / Real.Gamma s * (t ^ (s - a - 1) * Real.exp (-(c * t))) := by
      have hrpow : t ^ (s - 1) * t ^ (-a) = t ^ (s - a - 1) := by
        rw [← Real.rpow_add ht, ← sub_eq_add_neg, sub_right_comm]
      simp_rw [h_split]
      rw [integral_const_mul, hgauss t ht, ← hrpow]
      ring
    rw [← h_int_val, ← ofReal_integral_eq_lintegral_ofReal
      (.of_integral_ne_zero (h_int_val.trans_ne (by positivity)))
      (Filter.Eventually.of_forall fun x ↦ by dsimp only [F]; positivity)]
  -- Joint measurability of the mixture kernel, for Tonelli's theorem.
  have hF_meas : AEMeasurable (Function.uncurry fun x t ↦ ENNReal.ofReal (F x t))
      (ν.prod (volume.restrict (Ioi (0 : ℝ)))) :=
    ENNReal.measurable_ofReal.comp_aemeasurable <|
      aemeasurable_const.mul ((measurable_snd.aemeasurable.pow_const _).mul
        (Real.measurable_exp.comp_aemeasurable
          (((aemeasurable_const.add hq.comp_fst).mul measurable_snd.aemeasurable).neg)))
  -- Swap the two integrals and evaluate the `t`-integral by Euler's formula.
  rw [lintegral_congr_ae h_point, lintegral_lintegral_swap hF_meas,
    setLIntegral_congr_fun measurableSet_Ioi h_slice]
  simp_rw [ENNReal.ofReal_mul (div_nonneg hC.le hΓs.le)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_ofReal_rpow_mul_exp_neg_mul_Ioi (sub_pos.mpr ha) hc,
    ← ENNReal.ofReal_mul (div_nonneg hC.le hΓs.le)]

end TauCeti
