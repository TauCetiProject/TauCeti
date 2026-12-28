/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import TauCeti.Probability.Cdf
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# The solution of the Stein equation for the standard normal law

For a test function `h : ℝ → ℝ` and the standard normal law `γ = gaussianReal 0 1`, the
*Stein equation* is the first-order linear differential equation

  `f′(w) - w f(w) = h(w) - ∫ h dγ`.

Its left side is the Stein operator `f ↦ f′(x) - x f(x)` of the standard normal law, whose integral
against `γ` vanishes for instance for every `C¹` function `f` of compact support (Gaussian
integration by parts). Stein's method bounds the distance from a law `μ` to `γ` by integrating the
Stein equation against `μ`, which makes the solution and its regularity the basic objects of the
method.

This file defines the solution

  `f_h(w) = e^{w²/2} ∫_{t ≤ w} (h(t) - ∫ h dγ) e^{-t²/2} dt`

and proves that it solves the Stein equation at every point where `h` is continuous, for every
`h` integrable against `γ`; without continuity it solves it almost everywhere and in integrated
form, so `f_h` is locally absolutely continuous. It also records the equivalent form as an
integral over `(w, ∞)`, which shows that `f_h` has compact support when `h` has compact support
and `∫ h dγ = 0`, and it shows that every other solution differs from `f_h` by a multiple of
`e^{w²/2}`. Finally, `h ↦ f_h` is linear on functions integrable against `γ` and commutes with the
reflection `w ↦ -w` up to sign.

## Main definitions

* `TauCeti.Probability.steinSolution h`: the solution `f_h` of the Stein equation.

## Main statements

* `TauCeti.Probability.hasDerivAt_steinSolution`: if `h` is integrable against `γ` and
  continuous at `w`, then `f_h′(w) = w f_h(w) + h(w) - ∫ h dγ`.
* `TauCeti.Probability.ae_hasDerivAt_steinSolution`: the same equation at almost every `w`, for
  every `h` integrable against `γ`.
* `TauCeti.Probability.absolutelyContinuousOnInterval_steinSolution`: `f_h` is absolutely
  continuous on every compact interval.
* `TauCeti.Probability.steinSolution_sub_eq_integral`: the integrated form
  `f_h(y) - f_h(x) = ∫ w in x..y, (w f_h(w) + h(w) - ∫ h dγ)`.
* `TauCeti.Probability.contDiff_steinSolution`: for continuous integrable `h`, `f_h` is `C¹`.
* `TauCeti.Probability.steinSolution_add`, `TauCeti.Probability.steinSolution_sub`,
  `TauCeti.Probability.steinSolution_smul`: linearity of `h ↦ f_h`.
* `TauCeti.Probability.steinSolution_id`: the identity test function has solution `-1`.
* `TauCeti.Probability.steinSolution_sub_mul_id`: subtracting `x ↦ c x` from `h` adds `c` to
  `f_h`.
* `TauCeti.Probability.steinSolution_comp_neg`: `f_{h(-·)}(w) = -f_h(-w)`.
* `TauCeti.Probability.steinSolution_eq_integral_sub`: a two-sided Gaussian integral
  representation in terms of `h(w) - h(t)`.
* `TauCeti.Probability.mul_steinSolution_add_sub_integral_eq_integral_sub`: the same kind of
  representation of the right side `w f_h(w) + h(w) - ∫ h dγ` of the Stein equation.
* `TauCeti.Probability.steinSolution_eq_neg_integral_Ioi`: the form
  `f_h(w) = -e^{w²/2} ∫_{t > w} (h(t) - ∫ h dγ) e^{-t²/2} dt`.
* `TauCeti.Probability.tendsto_steinSolution_mul_exp_neg_sq_div_two`: the Gaussian-weighted
  solution tends to zero at both ends of the line.
* `TauCeti.Probability.hasCompactSupport_steinSolution`: if `h` has compact support and
  `∫ h dγ = 0`, then `f_h` has compact support.
* `TauCeti.Probability.forall_hasDerivAt_iff_eq_steinSolution_add`: the solutions of the Stein
  equation on `ℝ` are exactly the functions `f_h + a e^{w²/2}`.
* `TauCeti.Probability.steinSolution_measureReal_Ici`: the Stein solution of a finite measure's
  upper tail is the integral of the Stein solutions of lower half-line indicators.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293,
  Lemmas 2.2 and 2.5.
* F. Daly, *Upper bounds for Stein-type operators*, Electronic Journal of Probability 13 (2008),
  566–587, equation (1.1).
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology

namespace TauCeti.Probability

/-- The solution of the Stein equation `f′(w) - w f(w) = h(w) - ∫ h dγ` of the standard normal
law `γ = gaussianReal 0 1`:
`f_h(w) = e^{w²/2} ∫_{t ≤ w} (h(t) - ∫ h dγ) e^{-t²/2} dt`. -/
noncomputable def steinSolution (h : ℝ → ℝ) (w : ℝ) : ℝ :=
  exp (w ^ 2 / 2) * ∫ t in Iic w, (h t - ∫ x, h x ∂gaussianReal 0 1) * exp (-(t ^ 2 / 2))

/-- The defining formula of the Stein solution. -/
theorem steinSolution_def (h : ℝ → ℝ) (w : ℝ) :
    steinSolution h w =
      exp (w ^ 2 / 2) * ∫ t in Iic w, (h t - ∫ x, h x ∂gaussianReal 0 1) * exp (-(t ^ 2 / 2)) :=
  (rfl)

/-- The Stein solution written directly as a Gaussian integral, divided by the density. -/
theorem steinSolution_eq_integral_gaussianReal (h : ℝ → ℝ) (w : ℝ) :
    steinSolution h w =
      (∫ t in Iic w, h t - ∫ x, h x ∂gaussianReal 0 1 ∂gaussianReal 0 1) /
        gaussianPDFReal 0 1 w := by
  rw [setIntegral_gaussianReal_eq_setIntegral_smul one_ne_zero measurableSet_Iic,
    steinSolution_def]
  simp_rw [smul_eq_mul, exp_neg_sq_div_two_eq_mul_gaussianPDFReal, mul_left_comm _ (√(2 * π))]
  rw [integral_const_mul]
  rw [div_eq_mul_inv (∫ t in Iic w, _),
    ← exp_sq_div_two_mul_sqrt_eq_inv_gaussianPDFReal]
  simp only [mul_comm (gaussianPDFReal 0 1 _) (h _ - _)]
  ring

/-- The Stein solution of a test function, as a difference of Gaussian integrals divided by the
density. -/
theorem steinSolution_eq_div (h : ℝ → ℝ) (w : ℝ) :
    steinSolution h w = (∫ t, h t ∂(gaussianReal 0 1).restrict (Iic w) -
      (gaussianReal 0 1).real (Iic w) * ∫ x, h x ∂gaussianReal 0 1) /
        gaussianPDFReal 0 1 w := by
  by_cases hh : Integrable h (gaussianReal 0 1)
  · rw [steinSolution_eq_integral_gaussianReal, integral_sub hh.restrict (integrable_const _),
      setIntegral_const, smul_eq_mul]
  · simp only [steinSolution_eq_integral_gaussianReal, integral_undef hh, sub_zero, mul_zero]

/-- The Stein solution of the indicator of a half-line, as a function of the endpoint. -/
theorem steinSolution_indicator_Iic_eq_div (s w : ℝ) :
    steinSolution ((Iic s).indicator 1) w =
      (((gaussianReal 0 1).restrict (Iic w)).real (Iic s) -
        (gaussianReal 0 1).real (Iic w) * (gaussianReal 0 1).real (Iic s)) /
          gaussianPDFReal 0 1 w := by
  rw [steinSolution_eq_div, integral_indicator_one measurableSet_Iic,
    integral_indicator_one measurableSet_Iic]

/-- The Stein solution of the indicator of a half-line is integrable in the endpoint. -/
theorem integrable_steinSolution_indicator_Iic (ν : Measure ℝ) [IsFiniteMeasure ν]
    (w : ℝ) : Integrable (fun s ↦ steinSolution ((Iic s).indicator 1) w) ν := by
  simp_rw [steinSolution_indicator_Iic_eq_div]
  exact ((Measure.integrable_measureReal_Iic _ ν).sub
    ((Measure.integrable_measureReal_Iic _ ν).const_mul _)).div_const _

/-- **The Stein solution of a mixture of half-line indicators.** For a finite measure `ν` on
`ℝ`, the upper tail `t ↦ ν [t, ∞)` is the `ν`-integral over `s` of the indicators of `(-∞, s]`,
and its Stein solution is the integral of their Stein solutions. -/
theorem steinSolution_measureReal_Ici (ν : Measure ℝ) [IsFiniteMeasure ν] (w : ℝ) :
    steinSolution (fun t ↦ ν.real (Ici t)) w =
      ∫ s, steinSolution ((Iic s).indicator 1) w ∂ν := by
  simp_rw [steinSolution_indicator_Iic_eq_div]
  rw [steinSolution_eq_div, Measure.integral_measureReal_Ici,
    Measure.integral_measureReal_Ici, integral_div,
    integral_sub (Measure.integrable_measureReal_Iic _ ν)
      ((Measure.integrable_measureReal_Iic _ ν).const_mul _), integral_const_mul]

/-- A two-sided representation of the Stein solution in terms of increments of the test
function from its value at the evaluation point. -/
theorem steinSolution_eq_integral_sub {h : ℝ → ℝ}
    (hh : Integrable h (gaussianReal 0 1)) (w : ℝ) :
    steinSolution h w =
      (cdf (gaussianReal 0 1) w *
          (∫ t in Ioi w, h w - h t ∂gaussianReal 0 1) -
        (1 - cdf (gaussianReal 0 1) w) *
          (∫ t in Iic w, h w - h t ∂gaussianReal 0 1)) / gaussianPDFReal 0 1 w := by
  have hsum := intervalIntegral.integral_Iic_add_Ioi
    (b := w) hh.integrableOn hh.integrableOn
  rw [steinSolution_eq_integral_gaussianReal]
  simp only [integral_sub (integrable_const _).integrableOn hh.integrableOn,
    integral_sub hh.integrableOn (integrable_const _).integrableOn, setIntegral_const,
    smul_eq_mul, ← cdf_eq_real, Measure.measureReal_Ioi_eq_one_sub_cdf]
  congr 1
  linear_combination cdf (gaussianReal 0 1) w * hsum

/-- The Stein solution of a constant function vanishes. -/
@[simp]
theorem steinSolution_const (c : ℝ) : steinSolution (fun _ => c) = 0 := by
  ext w
  simp [steinSolution_def]

/-- The Stein solution of the zero function vanishes. -/
@[simp]
theorem steinSolution_zero : steinSolution 0 = 0 :=
  steinSolution_const 0

/-- The integrand of the Stein solution is Lebesgue integrable on `ℝ` when `h` is integrable
against the standard normal law. -/
theorem integrable_steinSolution_integrand {h : ℝ → ℝ} (hh : Integrable h (gaussianReal 0 1)) :
    Integrable fun t => (h t - ∫ x, h x ∂gaussianReal 0 1) * exp (-(t ^ 2 / 2)) := by
  have hg : Integrable (fun t => gaussianPDFReal 0 1 t • (h t - ∫ x, h x ∂gaussianReal 0 1)) :=
    (integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero).1
      (hh.sub (integrable_const _))
  refine (hg.const_mul (√(2 * π))).congr (ae_of_all _ fun t => ?_)
  simp only [smul_eq_mul, exp_neg_sq_div_two_eq_mul_gaussianPDFReal]
  ring

/-- The integrand of the Stein solution has integral `0` over `ℝ` when `h` is integrable against
the standard normal law. -/
theorem integral_steinSolution_integrand {h : ℝ → ℝ} (hh : Integrable h (gaussianReal 0 1)) :
    ∫ t, (h t - ∫ x, h x ∂gaussianReal 0 1) * exp (-(t ^ 2 / 2)) = 0 := by
  have hγ : ∫ t, (h t - ∫ x, h x ∂gaussianReal 0 1) ∂gaussianReal 0 1 = 0 := by
    rw [integral_sub hh (integrable_const _)]
    simp
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at hγ
  calc
    ∫ t, (h t - ∫ x, h x ∂gaussianReal 0 1) * exp (-(t ^ 2 / 2)) =
        √(2 * π) * ∫ t, gaussianPDFReal 0 1 t • (h t - ∫ x, h x ∂gaussianReal 0 1) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only [smul_eq_mul, exp_neg_sq_div_two_eq_mul_gaussianPDFReal]
      ring
    _ = 0 := by rw [hγ, mul_zero]

/-- The Stein solution is additive in `h` on functions integrable against the standard normal
law. -/
theorem steinSolution_add {h₁ h₂ : ℝ → ℝ} (hh₁ : Integrable h₁ (gaussianReal 0 1))
    (hh₂ : Integrable h₂ (gaussianReal 0 1)) :
    steinSolution (h₁ + h₂) = steinSolution h₁ + steinSolution h₂ := by
  ext w
  simp only [steinSolution_def, Pi.add_apply]
  rw [integral_add hh₁ hh₂, ← mul_add, ← integral_add
    (integrable_steinSolution_integrand hh₁).integrableOn
    (integrable_steinSolution_integrand hh₂).integrableOn]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  ring

/-- The Stein solution commutes with subtraction of functions integrable against the standard
normal law. -/
theorem steinSolution_sub {h₁ h₂ : ℝ → ℝ} (hh₁ : Integrable h₁ (gaussianReal 0 1))
    (hh₂ : Integrable h₂ (gaussianReal 0 1)) :
    steinSolution (h₁ - h₂) = steinSolution h₁ - steinSolution h₂ := by
  ext w
  simp only [steinSolution_def, Pi.sub_apply]
  rw [integral_sub hh₁ hh₂, ← mul_sub, ← integral_sub
    (integrable_steinSolution_integrand hh₁).integrableOn
    (integrable_steinSolution_integrand hh₂).integrableOn]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  ring

/-- The Stein solution commutes with scalar multiplication. -/
theorem steinSolution_smul (c : ℝ) (h : ℝ → ℝ) :
    steinSolution (c • h) = c • steinSolution h := by
  ext w
  simp only [steinSolution_def, Pi.smul_apply, smul_eq_mul]
  rw [integral_const_mul]
  simp_rw [← mul_sub, mul_assoc]
  rw [integral_const_mul]
  ring

/-- The Stein solution as an integral over `(w, ∞)`:
`f_h(w) = -e^{w²/2} ∫_{t > w} (h(t) - ∫ h dγ) e^{-t²/2} dt`. The two forms agree because the
integrand has integral `0` over `ℝ`. -/
theorem steinSolution_eq_neg_integral_Ioi {h : ℝ → ℝ} (hh : Integrable h (gaussianReal 0 1))
    (w : ℝ) :
    steinSolution h w = -(exp (w ^ 2 / 2) *
      ∫ t in Ioi w, (h t - ∫ x, h x ∂gaussianReal 0 1) * exp (-(t ^ 2 / 2))) := by
  have hg := integrable_steinSolution_integrand hh
  have hsum := intervalIntegral.integral_Iic_add_Ioi (b := w) hg.integrableOn hg.integrableOn
  rw [integral_steinSolution_integrand hh, add_eq_zero_iff_eq_neg] at hsum
  rw [steinSolution_def, hsum, mul_neg]

/-- The Stein solution times the Gaussian weight tends to zero at both ends of the line. -/
theorem tendsto_steinSolution_mul_exp_neg_sq_div_two {h : ℝ → ℝ}
    (hi : Integrable h (gaussianReal 0 1)) :
    Tendsto (fun x ↦ steinSolution h x * exp (-(x ^ 2 / 2))) (cocompact ℝ) (𝓝 0) := by
  rw [cocompact_eq_atBot_atTop, tendsto_sup]
  constructor
  · simp_rw [steinSolution_def, mul_right_comm (exp _) _ (exp _), ← exp_add,
      add_neg_cancel, exp_zero, one_mul]
    exact tendsto_integral_Iic_zero tendsto_id
  · simp_rw [steinSolution_eq_neg_integral_Ioi hi, neg_mul, mul_right_comm (exp _) _ (exp _),
      ← exp_add, add_neg_cancel, exp_zero, one_mul]
    rw [← neg_zero]
    exact (tendsto_integral_Ioi_zero tendsto_id).neg

/-- **Reflection.** The Stein solution of `h(-·)` at `w` is `-f_h(-w)`, by the symmetry of the
standard normal law. -/
theorem steinSolution_comp_neg {h : ℝ → ℝ} (hh : Integrable h (gaussianReal 0 1)) (w : ℝ) :
    steinSolution (fun x => h (-x)) w = -steinSolution h (-w) := by
  have hmap : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have hc : ∫ x, h (-x) ∂gaussianReal 0 1 = ∫ x, h x ∂gaussianReal 0 1 := by
    rw [← integral_map (φ := fun x => -x) measurable_neg.aemeasurable
      (by rw [hmap]; exact hh.aestronglyMeasurable), hmap]
  have hI := integral_comp_neg_Iic w
    (fun t => (h t - ∫ x, h x ∂gaussianReal 0 1) * exp (-(t ^ 2 / 2)))
  simp only [neg_sq] at hI
  rw [steinSolution_def, steinSolution_eq_neg_integral_Ioi hh, hc, hI, neg_sq, neg_neg]

/-- If `h` has compact support and `∫ h dγ = 0`, then its Stein solution has compact support. -/
theorem hasCompactSupport_steinSolution {h : ℝ → ℝ} (hh : Integrable h (gaussianReal 0 1))
    (hs : HasCompactSupport h) (h0 : ∫ x, h x ∂gaussianReal 0 1 = 0) :
    HasCompactSupport (steinSolution h) := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hs.isCompact.isBounded
  have hzero : ∀ t, r < |t| → h t = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport fun hmem => by
      have := hr hmem
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
      linarith
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) r) fun w hw => ?_
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hw
  rcases le_or_gt w 0 with hw0 | hw0
  · rw [steinSolution_def, setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
    intro t ht
    rw [mem_Iic] at ht
    rw [h0, hzero t (by rw [abs_of_nonpos hw0] at hw; rw [abs_of_nonpos (ht.trans hw0)]; linarith)]
    simp
  · rw [steinSolution_eq_neg_integral_Ioi hh, setIntegral_eq_zero_of_forall_eq_zero, mul_zero,
      neg_zero]
    intro t ht
    rw [mem_Ioi] at ht
    rw [h0, hzero t (by rw [abs_of_pos hw0] at hw; rw [abs_of_pos (hw0.trans ht)]; linarith)]
    simp

/-- The Stein solution is differentiable at every point where the integral of its integrand from
`0` has the integrand as derivative, with `f_h′(w) = w f_h(w) + h(w) - ∫ h dγ`. -/
theorem hasDerivAt_steinSolution_of_hasDerivAt {h : ℝ → ℝ}
    (hh : Integrable h (gaussianReal 0 1)) {w : ℝ}
    (hd : HasDerivAt
      (fun u => ∫ t in (0 : ℝ)..u, (h t - ∫ x, h x ∂gaussianReal 0 1) * exp (-(t ^ 2 / 2)))
      ((h w - ∫ x, h x ∂gaussianReal 0 1) * exp (-(w ^ 2 / 2))) w) :
    HasDerivAt (steinSolution h)
      (w * steinSolution h w + h w - ∫ x, h x ∂gaussianReal 0 1) w := by
  set c := ∫ x, h x ∂gaussianReal 0 1
  set g : ℝ → ℝ := fun t => (h t - c) * exp (-(t ^ 2 / 2)) with hg_def
  have hg : Integrable g := integrable_steinSolution_integrand hh
  -- Split the integral over `(-∞, u]` at `0`.
  have hI : (fun u => ∫ t in Iic u, g t) = fun u => (∫ t in Iic 0, g t) + ∫ t in 0..u, g t := by
    ext u
    rw [← intervalIntegral.integral_Iic_sub_Iic hg.integrableOn hg.integrableOn]
    ring
  have hderI : HasDerivAt (fun u => ∫ t in Iic u, g t) (g w) w := by
    rw [hI]
    exact hd.const_add _
  have hf : steinSolution h = fun u => exp (u ^ 2 / 2) * ∫ t in Iic u, g t := by
    ext u
    rw [steinSolution_def, hg_def]
  have hexp : exp (w ^ 2 / 2) * exp (-(w ^ 2 / 2)) = 1 := by
    rw [exp_neg, mul_inv_cancel₀ (exp_ne_zero _)]
  convert (hasDerivAt_exp_sq_div_two w).mul hderI using 1
  rw [hf, hg_def]
  linear_combination (c - h w) * hexp

/-- **The Stein equation.** If `h` is integrable against the standard normal law `γ` and continuous
at `w`, then the Stein solution `f_h` is differentiable at `w` with
`f_h′(w) = w f_h(w) + h(w) - ∫ h dγ`. -/
theorem hasDerivAt_steinSolution {h : ℝ → ℝ} (hh : Integrable h (gaussianReal 0 1)) {w : ℝ}
    (hw : ContinuousAt h w) :
    HasDerivAt (steinSolution h)
      (w * steinSolution h w + h w - ∫ x, h x ∂gaussianReal 0 1) w :=
  hasDerivAt_steinSolution_of_hasDerivAt hh <|
    intervalIntegral.integral_hasDerivAt_right
      (integrable_steinSolution_integrand hh).intervalIntegrable
      (integrable_steinSolution_integrand hh).aestronglyMeasurable.stronglyMeasurableAtFilter
      ((hw.sub continuousAt_const).mul (by fun_prop))

/-- **The Stein equation almost everywhere.** If `h` is integrable against the standard normal law
`γ`, then for almost every `w` the Stein solution is differentiable at `w` with
`f_h′(w) = w f_h(w) + h(w) - ∫ h dγ`; no continuity of `h` is needed. -/
theorem ae_hasDerivAt_steinSolution {h : ℝ → ℝ} (hh : Integrable h (gaussianReal 0 1)) :
    ∀ᵐ w, HasDerivAt (steinSolution h)
      (w * steinSolution h w + h w - ∫ x, h x ∂gaussianReal 0 1) w := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral
    (integrable_steinSolution_integrand hh).locallyIntegrable] with w hw
  exact hasDerivAt_steinSolution_of_hasDerivAt hh (hw 0)

/-- If `h` is integrable against the standard normal law, then the Stein solution is absolutely
continuous on every compact interval. -/
theorem absolutelyContinuousOnInterval_steinSolution {h : ℝ → ℝ}
    (hh : Integrable h (gaussianReal 0 1)) (x y : ℝ) :
    AbsolutelyContinuousOnInterval (steinSolution h) x y := by
  set g : ℝ → ℝ := fun t => (h t - ∫ x, h x ∂gaussianReal 0 1) * exp (-(t ^ 2 / 2))
  have hg : Integrable g := integrable_steinSolution_integrand hh
  -- `f_h = e^{u²/2} (∫_{t ≤ x} g + ∫_x^u g)` is a product of absolutely continuous functions.
  have hexp : AbsolutelyContinuousOnInterval (fun u : ℝ => exp (u ^ 2 / 2)) x y :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hG : AbsolutelyContinuousOnInterval
      (fun u => (∫ t in Iic x, g t) + ∫ t in x..u, g t) x y :=
    (contDiffOn_const.absolutelyContinuousOnInterval).fun_add
      (hg.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  refine (hexp.mul hG).congr fun u _ => ?_
  rw [Pi.mul_apply, steinSolution_def,
    ← intervalIntegral.integral_Iic_sub_Iic hg.integrableOn hg.integrableOn, add_sub_cancel]

/-- **The Stein equation in integrated form.** If `h` is integrable against the standard normal
law `γ`, then for all real `x`, `y`,
`f_h(y) - f_h(x) = ∫ w in x..y, (w f_h(w) + h(w) - ∫ h dγ)`. So `f_h` is locally absolutely
continuous, with `w ↦ w f_h(w) + h(w) - ∫ h dγ` as a version of its derivative. -/
theorem steinSolution_sub_eq_integral {h : ℝ → ℝ} (hh : Integrable h (gaussianReal 0 1))
    (x y : ℝ) :
    steinSolution h y - steinSolution h x =
      ∫ w in x..y, (w * steinSolution h w + h w - ∫ t, h t ∂gaussianReal 0 1) := by
  rw [← (absolutelyContinuousOnInterval_steinSolution hh x y).integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_hasDerivAt_steinSolution hh] with w hw _ using hw.deriv

/-- The derivative of the Stein solution at a point where `h` is continuous. -/
theorem deriv_steinSolution {h : ℝ → ℝ} (hh : Integrable h (gaussianReal 0 1)) {w : ℝ}
    (hw : ContinuousAt h w) :
    deriv (steinSolution h) w = w * steinSolution h w + h w - ∫ x, h x ∂gaussianReal 0 1 :=
  (hasDerivAt_steinSolution hh hw).deriv

/-- The right side `w f_h(w) + h(w) - ∫ h dγ` of the Stein equation as a combination of two
integrals of `h(w) - h(t)`, one on either side of `w`. This holds at every `w`, with no
continuity of `h`. -/
theorem mul_steinSolution_add_sub_integral_eq_integral_sub {h : ℝ → ℝ}
    (hh : Integrable h (gaussianReal 0 1)) (w : ℝ) :
    w * steinSolution h w + h w - ∫ x, h x ∂gaussianReal 0 1 =
      (1 - w * ((1 - cdf (gaussianReal 0 1) w) / gaussianPDFReal 0 1 w)) *
          (∫ t in Iic w, h w - h t ∂gaussianReal 0 1) +
        (1 + w * (cdf (gaussianReal 0 1) w / gaussianPDFReal 0 1 w)) *
          (∫ t in Ioi w, h w - h t ∂gaussianReal 0 1) := by
  have hi : Integrable (fun t => h w - h t) (gaussianReal 0 1) :=
    (integrable_const _).sub hh
  have hsum := intervalIntegral.integral_Iic_add_Ioi
    (b := w) hi.integrableOn hi.integrableOn
  simp only [integral_sub (integrable_const _) hh, integral_const, probReal_univ,
    smul_eq_mul, one_mul] at hsum
  rw [steinSolution_eq_integral_sub hh]
  linear_combination -hsum

/-- The derivative of the Stein solution as a nonnegative combination of two integrals of
`h(w) - h(t)`, one on either side of `w`. -/
theorem deriv_steinSolution_eq_integral_sub {h : ℝ → ℝ}
    (hh : Integrable h (gaussianReal 0 1)) {w : ℝ} (hc : ContinuousAt h w) :
    deriv (steinSolution h) w =
      (1 - w * ((1 - cdf (gaussianReal 0 1) w) / gaussianPDFReal 0 1 w)) *
          (∫ t in Iic w, h w - h t ∂gaussianReal 0 1) +
        (1 + w * (cdf (gaussianReal 0 1) w / gaussianPDFReal 0 1 w)) *
          (∫ t in Ioi w, h w - h t ∂gaussianReal 0 1) := by
  rw [deriv_steinSolution hh hc]
  exact mul_steinSolution_add_sub_integral_eq_integral_sub hh w

/-- For a continuous `h` integrable against the standard normal law, the Stein solution is
differentiable. -/
theorem differentiable_steinSolution {h : ℝ → ℝ} (hh : Integrable h (gaussianReal 0 1))
    (hc : Continuous h) : Differentiable ℝ (steinSolution h) :=
  fun _ => (hasDerivAt_steinSolution hh hc.continuousAt).differentiableAt

/-- For a continuous `h` integrable against the standard normal law, the Stein solution is
continuously differentiable. -/
theorem contDiff_steinSolution {h : ℝ → ℝ} (hh : Integrable h (gaussianReal 0 1))
    (hc : Continuous h) : ContDiff ℝ 1 (steinSolution h) := by
  have hd := differentiable_steinSolution hh hc
  rw [contDiff_one_iff_deriv]
  refine ⟨hd, ?_⟩
  rw [show deriv (steinSolution h) =
      fun w => w * steinSolution h w + h w - ∫ x, h x ∂gaussianReal 0 1 from
    funext fun w => deriv_steinSolution hh hc.continuousAt]
  exact (continuous_id.mul hd.continuous).add hc |>.sub continuous_const

/-- **The solutions of the Stein equation.** For a continuous `h` integrable against the standard
normal law `γ`, a function `g` solves `g′(w) = w g(w) + h(w) - ∫ h dγ` at every `w` if and only if
it is the Stein solution plus a multiple of `e^{w²/2}`. -/
theorem forall_hasDerivAt_iff_eq_steinSolution_add {h : ℝ → ℝ}
    (hh : Integrable h (gaussianReal 0 1)) (hc : Continuous h) {g : ℝ → ℝ} :
    (∀ w, HasDerivAt g (w * g w + h w - ∫ x, h x ∂gaussianReal 0 1) w) ↔
      ∃ a : ℝ, g = fun w => steinSolution h w + a * exp (w ^ 2 / 2) := by
  constructor
  · intro hg
    refine ⟨g 0 - steinSolution h 0, funext fun w => ?_⟩
    -- `(g - f_h)(u) e^{-u²/2}` has derivative `0`, so it is constant.
    have he : ∀ u, HasDerivAt (fun u => (g u - steinSolution h u) * exp (-(u ^ 2 / 2))) 0 u :=
      fun u => by
        convert ((hg u).sub (hasDerivAt_steinSolution hh hc.continuousAt)).mul
          (hasDerivAt_exp_neg_sq_div_two u) using 1
        rw [Pi.sub_apply]
        ring
    have hconst : (g w - steinSolution h w) * exp (-(w ^ 2 / 2)) = g 0 - steinSolution h 0 := by
      have := is_const_of_deriv_eq_zero (fun u => (he u).differentiableAt)
        (fun u => (he u).deriv) w 0
      rwa [zero_pow two_ne_zero, zero_div, neg_zero, exp_zero, mul_one] at this
    have hexp : exp (-(w ^ 2 / 2)) * exp (w ^ 2 / 2) = 1 := by
      rw [exp_neg, inv_mul_cancel₀ (exp_ne_zero _)]
    linear_combination exp (w ^ 2 / 2) * hconst - (g w - steinSolution h w) * hexp
  · rintro ⟨a, rfl⟩ w
    convert (hasDerivAt_steinSolution hh hc.continuousAt).add
      ((hasDerivAt_exp_sq_div_two w).const_mul a) using 1
    ring

/-- The Stein solution of the identity test function is the constant `-1`. -/
@[simp] theorem steinSolution_id : steinSolution id = (-1 : ℝ → ℝ) := by
  ext w
  have hderiv : ∀ t, HasDerivAt (fun t : ℝ => -exp (-(t ^ 2 / 2))) (t * exp (-(t ^ 2 / 2))) t :=
    fun t => by
      convert (hasDerivAt_exp_neg_sq_div_two t).fun_neg using 1; ring
  have hint : Integrable fun t : ℝ => t * exp (-(t ^ 2 / 2)) := by
    have hi : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
      memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
    simpa only [id_eq, integral_id_gaussianReal, sub_zero] using
      integrable_steinSolution_integrand hi
  have hlim : Tendsto (fun t : ℝ => -exp (-(t ^ 2 / 2))) atBot (𝓝 (-0)) := by
    simpa only [Real.rpow_zero, one_mul, neg_mul, ← div_eq_inv_mul] using
      ((tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (inv_pos.mpr two_pos) 0).mono_left
        atBot_le_cocompact).neg
  have hI : ∫ t in Iic w, t * exp (-(t ^ 2 / 2)) = -exp (-(w ^ 2 / 2)) - -0 :=
    integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ => hderiv t) hint.integrableOn hlim
  rw [steinSolution_def]
  simp only [id_eq, integral_id_gaussianReal, sub_zero, hI, neg_zero, Pi.neg_apply, Pi.one_apply]
  rw [mul_neg, exp_neg, mul_inv_cancel₀ (exp_ne_zero _)]

/-- Subtracting a linear function `x ↦ c x` from the test function adds its slope `c` to the
Stein solution. -/
theorem steinSolution_sub_mul_id {g : ℝ → ℝ} (hg : Integrable g (gaussianReal 0 1))
    (c : ℝ) : steinSolution (fun x => g x - c * x) = fun w => steinSolution g w + c := by
  have hid : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have he : (fun x => g x - c * x) = g - c • id := by
    ext x
    simp
  ext w
  simp [he, steinSolution_sub hg (hid.smul c), steinSolution_smul]

end TauCeti.Probability
