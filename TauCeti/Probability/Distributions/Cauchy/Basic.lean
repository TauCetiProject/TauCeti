/-
Copyright (c) 2026 The Tau Ceti contributors and Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jon Crall, GPT 5.6 High
-/
module

import Mathlib.Analysis.Fourier.Inversion
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Analysis.Fourier.Exp.NegAbs
public import TauCeti.Probability.Distributions.Dirac

/-!
# Elementary theory of the Cauchy law

This file develops the elementary transform theory of Mathlib's Cauchy law. For nonzero scale
`γ` the cumulative distribution function at `x` is

`1 / 2 + arctan ((x - x₀) / γ) / π`,

and for every scale, including the degenerate one, the characteristic function is

`t ↦ exp (t x₀ i - γ |t|)`.

The nondegenerate law has no first absolute moment, and its exponential integrand is integrable
only at rate zero. These statements record the sharp heavy-tail behavior that distinguishes the
Cauchy family from the light-tailed distributions developed alongside it.

At scale zero Mathlib defines `cauchyMeasure x₀ 0` to be the Dirac mass at `x₀`. The file records
the corresponding cumulative distribution function, mean, variance, exponential-integrability
domain, moment-generating function, and cumulant-generating function. Keeping the singular case
separate prevents the density calculation for positive scale from being applied where the law is
not absolutely continuous; the characteristic function, by contrast, is a single formula covering
both cases.

The characteristic function is obtained from the Fourier inversion theorem applied to
`TauCeti.fourier_exp_neg_mul_abs`: the Fourier transform of the two-sided exponential of rate
`2 π γ` is the centred Cauchy density of scale `γ`, so inverting it pairs that density against
`exp (i t x)` and returns the two-sided exponential again. The exponent in the resulting formula
is linear in `x₀` and `γ`, so products of characteristic functions add the locations and scales.
Hence convolving Cauchy laws adds their parameters, and scaling a sum of `n` independent copies by
`1 / n` restores the original parameters. Thus the sample mean of independent Cauchy variables with
a common location and scale has exactly the parent law.

## Main results

* `TauCeti.Probability.hasDerivAt_arctan_div_pi` — the derivative underlying the cdf formula;
* `TauCeti.Probability.integral_Iic_cauchyPDFReal` — the integral of the Cauchy density over a left
  half-line;
* `TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero` — the Cauchy cdf at nonzero scale;
* `TauCeti.Probability.cauchyMeasure_closedBall` — the mass of an interval centred at the location
  parameter;
* `TauCeti.Probability.cauchyMeasure_Ioi` — the mass of a right half-line;
* `TauCeti.Probability.cdf_cauchyMeasure_zero_scale` — the cdf of the zero-scale Dirac law;
* `TauCeti.Probability.not_integrable_id_cauchyMeasure` — a nondegenerate Cauchy law has no first
  moment;
* `TauCeti.Probability.not_integrable_pow_cauchyMeasure` — every positive integer power is
  nonintegrable for a nondegenerate Cauchy law;
* `TauCeti.Probability.integrableExpSet_id_cauchyMeasure` — its exponential-integrability domain is
  `{0}`;
* `TauCeti.Probability.integrable_exp_mul_id_cauchyMeasure_iff` — an exponential integrand is
  integrable exactly when its scale or rate is zero;
* `TauCeti.Probability.integral_id_cauchyMeasure_zero_scale` and
  `TauCeti.Probability.variance_id_cauchyMeasure_zero_scale` — the zero-scale mean and variance;
* `TauCeti.Probability.integrableExpSet_id_cauchyMeasure_zero_scale`,
  `TauCeti.Probability.mgf_id_cauchyMeasure_zero_scale`, and
  `TauCeti.Probability.cgf_id_cauchyMeasure_zero_scale` — the zero-scale exponential moments;
* `TauCeti.Probability.cauchyPDFReal_zero_loc_isBigO_rpow_neg_two` — centred Cauchy density
  has quadratic decay at infinity;
* `TauCeti.Probability.contDiff_cauchyPDFReal` — the Cauchy density is smooth;
* `TauCeti.Probability.fourier_exp_neg_mul_abs_eq_cauchyPDFReal_zero_loc` and
  `TauCeti.Probability.integral_exp_mul_I_mul_cauchyPDFReal_zero_loc` — the Fourier pair behind the
  transform;
* `TauCeti.Probability.cauchyMeasure_map_add_const` — translation changes the location parameter;
* `TauCeti.Probability.charFun_cauchyMeasure` — the characteristic function of `cauchyMeasure x₀ γ`;
* `TauCeti.Probability.cauchyMeasure_conv_cauchyMeasure` — convolution adds locations and scales;
* the results in `ProbabilityTheory.HasLaw` transfer the sharp moment and exponential-integrability
  statements, together with the zero-scale moments and transforms, to Cauchy random variables;
* `ProbabilityTheory.IndepFun.hasLaw_add_cauchyMeasure` — the same for sums of independent
  Cauchy variables;
* `ProbabilityTheory.iIndepFun.hasLaw_average_cauchyMeasure` — stability of the family under
  averaging;
* `ProbabilityTheory.iIndepFun.tendstoInDistribution_of_hasLaw_cauchyMeasure` — the averages of the
  first `n` variables of an independent Cauchy sequence converge in distribution to the same law.

## References

* N. L. Johnson, S. Kotz, N. Balakrishnan, *Continuous Univariate Distributions*, vol. 1,
  2nd ed., Wiley, 1994.

## Provenance

The centred-density quadratic decay estimate is adapted from the Cauchy-lattice
Poisson development in the [AIQ-Kitware DKPS formalization]
(https://github.com/AIQ-Kitware/aiq-dkps-formalization), Apache-2.0;
Jon Crall and GPT 5.6 High.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped ENNReal NNReal ProbabilityTheory

namespace TauCeti.Probability

/-- The centred Cauchy density is `O(|x|⁻²)` at infinity, including zero scale. -/
theorem cauchyPDFReal_zero_loc_isBigO_rpow_neg_two (γ : ℝ≥0) :
    (fun x : ℝ => cauchyPDFReal 0 γ x)
      =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-2 : ℝ)) := by
  refine IsBigO.of_bound ((γ : ℝ) / Real.pi) ?_
  filter_upwards [isCompact_Icc.compl_mem_cocompact] with x hx
  have hxabs : 1 ≤ |x| := by
    have hnle : ¬ |x| ≤ 1 := by
      simpa only [mem_compl_iff, mem_Icc, abs_le] using hx
    exact (lt_of_not_ge hnle).le
  have hx0 : x ≠ 0 := by
    intro h
    subst x
    norm_num at hxabs
  have hpdf_nonneg : 0 ≤ cauchyPDFReal 0 γ x := by
    rw [cauchyPDFReal_def]
    positivity
  simp only [Real.norm_eq_abs, abs_of_nonneg hpdf_nonneg,
    Real.rpow_neg (abs_nonneg x), Real.rpow_two, sq_abs]
  rw [abs_of_nonneg (inv_nonneg.mpr (sq_nonneg x)), cauchyPDFReal_def]
  simp only [sub_zero]
  calc
    Real.pi⁻¹ * (γ : ℝ) * (x ^ 2 + (γ : ℝ) ^ 2)⁻¹ =
        ((γ : ℝ) / Real.pi) / (x ^ 2 + (γ : ℝ) ^ 2) := by ring
    _ ≤ ((γ : ℝ) / Real.pi) / x ^ 2 := by
      exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_ne_zero hx0)
        (by nlinarith [sq_nonneg (γ : ℝ)])
    _ = ((γ : ℝ) / Real.pi) * (x ^ 2)⁻¹ := div_eq_mul_inv _ _

/-- The Cauchy density is smooth, including at zero scale, where it vanishes identically. -/
theorem contDiff_cauchyPDFReal (x₀ : ℝ) (γ : ℝ≥0) {n : WithTop ℕ∞} :
    ContDiff ℝ n (cauchyPDFReal x₀ γ) := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · rw [cauchyPDFReal_scale_zero]
    exact contDiff_const
  · have h : cauchyPDFReal x₀ γ = fun x ↦ Real.pi⁻¹ * γ * ((x - x₀) ^ 2 + (γ : ℝ) ^ 2)⁻¹ :=
      funext (cauchyPDFReal_def x₀ γ)
    rw [h]
    exact contDiff_const.mul ((((contDiff_id.sub contDiff_const).pow 2).add contDiff_const).inv
      fun x ↦ by positivity)

/-- The scaled arctangent has the Cauchy density as its derivative. -/
theorem hasDerivAt_arctan_div_pi (x₀ : ℝ) (γ : ℝ≥0) (y : ℝ) :
    HasDerivAt (fun z => Real.arctan ((z - x₀) / (γ : ℝ)) / Real.pi)
      (cauchyPDFReal x₀ γ y) y := by
  have hinner : HasDerivAt (fun z : ℝ => (z - x₀) / (γ : ℝ)) (γ : ℝ)⁻¹ y := by
    simpa only [one_div] using ((hasDerivAt_id' y).sub_const x₀).div_const (γ : ℝ)
  have h := ((Real.hasDerivAt_arctan ((y - x₀) / (γ : ℝ))).comp y hinner).div_const
    Real.pi
  have hvalue :
      ((1 / (1 + ((y - x₀) / (γ : ℝ)) ^ 2)) * (γ : ℝ)⁻¹) / Real.pi =
        cauchyPDFReal x₀ γ y := by
    rw [cauchyPDFReal_def', NNReal.coe_inv]
    ring
  simpa only [Function.comp_apply, hvalue] using h

/-- The integral of a nondegenerate Cauchy density over a left half-line is given by the scaled
arctangent. -/
theorem integral_Iic_cauchyPDFReal (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) (x : ℝ) :
    ∫ y in Iic x, cauchyPDFReal x₀ γ y =
      1 / 2 + Real.arctan ((x - x₀) / (γ : ℝ)) / Real.pi := by
  let F : ℝ → ℝ := fun y => Real.arctan ((y - x₀) / (γ : ℝ)) / Real.pi
  have hint : IntegrableOn (cauchyPDFReal x₀ γ) (Iic x) :=
    (integrable_cauchyPDFReal (γ := γ) x₀).integrableOn
  have hsub_bot : Tendsto (fun y : ℝ => y - x₀) atBot atBot := by
    simpa [sub_eq_add_neg] using tendsto_atBot_add_const_right atBot (-x₀) tendsto_id
  have hinner_bot : Tendsto (fun y : ℝ => (y - x₀) / (γ : ℝ)) atBot atBot :=
    hsub_bot.atBot_div_const (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hγ))
  have hF_bot : Tendsto F atBot (nhds ((-(Real.pi / 2)) / Real.pi)) := by
    have harctan : Tendsto (fun y : ℝ => Real.arctan ((y - x₀) / (γ : ℝ))) atBot
        (nhds (-(Real.pi / 2))) :=
      (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hinner_bot
    simpa only [F] using harctan.div_const Real.pi
  rw [integral_Iic_of_hasDerivAt_of_tendsto'
    (fun y _ => hasDerivAt_arctan_div_pi x₀ γ y) hint hF_bot]
  field_simp [Real.pi_ne_zero]
  ring

/-- **The cumulative distribution function of a nondegenerate Cauchy law.** -/
@[simp]
theorem cdf_cauchyMeasure_of_scale_ne_zero (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) (x : ℝ) :
    cdf (cauchyMeasure x₀ γ) x =
      1 / 2 + Real.arctan ((x - x₀) / (γ : ℝ)) / Real.pi := by
  rw [cdf_eq_real, cauchyMeasure_of_scale_ne_zero x₀ hγ, funext (cauchyPDF_def x₀ γ)]
  rw [MeasureTheory.measureReal_withDensity_ofReal (ae_of_all _ fun y ↦ (cauchyPDF_pos x₀ hγ y).le)
    nullMeasurableSet_Iic (measurable_cauchyPDFReal x₀ γ).aemeasurable]
  exact integral_Iic_cauchyPDFReal x₀ hγ x

/-- A nondegenerate Cauchy law of location `x₀` and scale `γ` gives the interval `[x₀ - r, x₀ + r]`
the mass `(2 / π) arctan (r / γ)`. For `r < 0` both sides are `0`. -/
theorem cauchyMeasure_closedBall (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) (r : ℝ) :
    cauchyMeasure x₀ γ (Metric.closedBall x₀ r) =
      ENNReal.ofReal (2 / Real.pi * Real.arctan (r / γ)) := by
  have : NullSingletonClass (cauchyMeasure x₀ γ) := by
    rw [cauchyMeasure_of_scale_ne_zero x₀ hγ]
    infer_instance
  rw [Real.closedBall_eq_Icc, ← measure_congr Ioc_ae_eq_Icc, ← measure_cdf (cauchyMeasure x₀ γ),
    StieltjesFunction.measure_Ioc, cdf_cauchyMeasure_of_scale_ne_zero x₀ hγ,
    cdf_cauchyMeasure_of_scale_ne_zero x₀ hγ]
  congr 1
  rw [add_sub_cancel_left, sub_sub_cancel_left, neg_div, Real.arctan_neg]
  ring

/-- A nondegenerate Cauchy law of location `x₀` and scale `γ` gives the half-line `(x, ∞)` the mass
`1 / 2 - arctan ((x - x₀) / γ) / π`. This is `1 / 2` at the location `x = x₀`. -/
theorem cauchyMeasure_Ioi (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) (x : ℝ) :
    cauchyMeasure x₀ γ (Set.Ioi x) =
      ENNReal.ofReal (1 / 2 - Real.arctan ((x - x₀) / γ) / Real.pi) := by
  rw [← measure_cdf (cauchyMeasure x₀ γ),
    StieltjesFunction.measure_Ioi _ (tendsto_cdf_atTop (cauchyMeasure x₀ γ)),
    cdf_cauchyMeasure_of_scale_ne_zero x₀ hγ]
  congr 1
  ring

/-- **The cumulative distribution function at zero scale.** Mathlib totalizes the Cauchy family
by setting `cauchyMeasure x₀ 0 = Measure.dirac x₀`. -/
theorem cdf_cauchyMeasure_zero_scale (x₀ x : ℝ) :
    cdf (cauchyMeasure x₀ 0) x = if x₀ ≤ x then 1 else 0 := by
  rw [cauchyMeasure_zero_scale, cdf_dirac]

/-- The mean of the zero-scale Cauchy law is its location. -/
theorem integral_id_cauchyMeasure_zero_scale (x₀ : ℝ) :
    ∫ x, x ∂cauchyMeasure x₀ 0 = x₀ := by
  rw [cauchyMeasure_zero_scale, integral_dirac]

/-- The zero-scale Cauchy law has zero variance. -/
theorem variance_id_cauchyMeasure_zero_scale (x₀ : ℝ) :
    variance id (cauchyMeasure x₀ 0) = 0 := by
  rw [cauchyMeasure_zero_scale, variance_dirac]

/-- Every exponential moment of the zero-scale Cauchy law exists. -/
theorem integrableExpSet_id_cauchyMeasure_zero_scale (x₀ : ℝ) :
    integrableExpSet id (cauchyMeasure x₀ 0) = Set.univ := by
  rw [cauchyMeasure_zero_scale, integrableExpSet_dirac]

/-- The moment-generating function of the zero-scale Cauchy law. -/
theorem mgf_id_cauchyMeasure_zero_scale (x₀ t : ℝ) :
    mgf id (cauchyMeasure x₀ 0) t = Real.exp (t * x₀) := by
  rw [cauchyMeasure_zero_scale, mgf_dirac', id_eq]

/-- The cumulant-generating function of the zero-scale Cauchy law. -/
theorem cgf_id_cauchyMeasure_zero_scale (x₀ t : ℝ) :
    cgf id (cauchyMeasure x₀ 0) t = t * x₀ := by
  rw [cauchyMeasure_zero_scale, cgf_dirac', id_eq]

section Integrability

variable {γ : ℝ≥0}

/-- **Integrability transfer at nonzero scale.** A function is integrable against a nondegenerate
Cauchy law exactly when its density-weighted version is Lebesgue integrable. -/
theorem integrable_cauchyMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : ℝ) (hγ : γ ≠ 0) {g : ℝ → E} :
    Integrable g (cauchyMeasure x₀ γ) ↔ Integrable fun x ↦ cauchyPDFReal x₀ γ x • g x := by
  rw [cauchyMeasure_of_scale_ne_zero x₀ hγ, funext (cauchyPDF_def x₀ γ)]
  exact MeasureTheory.integrable_withDensity_ofReal_iff (measurable_cauchyPDFReal x₀ γ).aemeasurable
    (ae_of_all _ fun x ↦ (cauchyPDF_pos x₀ hγ x).le)

/-- **Integral transfer at nonzero scale.** An integral against a nondegenerate Cauchy law is the
density-weighted Lebesgue integral. -/
theorem integral_cauchyMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : ℝ) (hγ : γ ≠ 0) (g : ℝ → E) :
    ∫ x, g x ∂cauchyMeasure x₀ γ = ∫ x, cauchyPDFReal x₀ γ x • g x := by
  rw [cauchyMeasure_of_scale_ne_zero x₀ hγ, funext (cauchyPDF_def x₀ γ)]
  exact MeasureTheory.integral_withDensity_ofReal (measurable_cauchyPDFReal x₀ γ).aemeasurable
    (ae_of_all _ fun x ↦ (cauchyPDF_pos x₀ hγ x).le) g

private lemma eventually_cauchyPDFReal_ge (x₀ : ℝ) (hγ : γ ≠ 0) :
    ∀ᶠ x in atTop,
      Real.pi⁻¹ * (γ : ℝ) / (5 * x ^ 2) ≤ cauchyPDFReal x₀ γ x := by
  have hγpos : (0 : ℝ) < γ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hγ)
  filter_upwards [eventually_ge_atTop (max 1 (max |x₀| (γ : ℝ)))] with x hx
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hxpos : 0 < x := zero_lt_one.trans_le hx1
  have hx₀ : |x₀| ≤ x := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hx)
  have hγx : (γ : ℝ) ≤ x := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx)
  have hdiff_nonneg : 0 ≤ x - x₀ := by
    have : x₀ ≤ |x₀| := le_abs_self x₀
    linarith
  have hdiff_le : x - x₀ ≤ 2 * x := by
    have : -x ≤ x₀ := by
      have := neg_abs_le x₀
      linarith
    linarith
  have hdiff_sq : (x - x₀) ^ 2 ≤ (2 * x) ^ 2 :=
    (sq_le_sq₀ hdiff_nonneg (by positivity)).2 hdiff_le
  have hγsq : (γ : ℝ) ^ 2 ≤ x ^ 2 := (sq_le_sq₀ hγpos.le hxpos.le).2 hγx
  have hdenom : (x - x₀) ^ 2 + (γ : ℝ) ^ 2 ≤ 5 * x ^ 2 := by
    nlinarith
  rw [cauchyPDFReal_def]
  have hc : 0 < Real.pi⁻¹ * (γ : ℝ) := by positivity
  have hdenom_pos : 0 < (x - x₀) ^ 2 + (γ : ℝ) ^ 2 := by positivity
  have hfive_pos : 0 < 5 * x ^ 2 := by positivity
  simpa only [div_eq_mul_inv] using
    (mul_le_mul_of_nonneg_left ((inv_le_inv₀ hfive_pos hdenom_pos).2 hdenom) hc.le)

private theorem not_integrable_exp_mul_cauchyPDFReal_of_pos (x₀ : ℝ) (hγ : γ ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    ¬ Integrable (fun x : ℝ ↦ cauchyPDFReal x₀ γ x * Real.exp (t * x)) volume := by
  let c : ℝ := Real.pi⁻¹ * (γ : ℝ)
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hlarge : ∀ᶠ x in atTop, 5 / c ≤ Real.exp (t * x) / x ^ (2 : ℝ) :=
    (tendsto_exp_mul_div_rpow_atTop 2 t ht).eventually_ge_atTop (5 / c)
  have hbound : ∀ᶠ x in atTop,
      (1 : ℝ) ≤ cauchyPDFReal x₀ γ x * Real.exp (t * x) := by
    filter_upwards [eventually_cauchyPDFReal_ge x₀ hγ, hlarge,
      eventually_ge_atTop (1 : ℝ)] with x hpdf hexp hx
    have hxpos : 0 < x := zero_lt_one.trans_le hx
    rw [Real.rpow_two] at hexp
    calc
      (1 : ℝ) = (c / 5) * (5 / c) := by field_simp
      _ ≤ (c / 5) * (Real.exp (t * x) / x ^ 2) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = Real.exp (t * x) * (c / (5 * x ^ (2 : ℕ))) := by
        field_simp
      _ = (c / (5 * x ^ (2 : ℕ))) * Real.exp (t * x) := mul_comm _ _
      _ ≤ cauchyPDFReal x₀ γ x * Real.exp (t * x) :=
        mul_le_mul_of_nonneg_right hpdf (Real.exp_pos _).le
  exact MeasureTheory.not_integrable_of_eventually_le_atTop one_pos hbound

/-- A nondegenerate Cauchy law has no first absolute moment. -/
theorem not_integrable_id_cauchyMeasure (x₀ : ℝ) (hγ : γ ≠ 0) :
    ¬ Integrable id (cauchyMeasure x₀ γ) := by
  rw [integrable_cauchyMeasure_iff x₀ hγ]
  simp only [id_eq, smul_eq_mul]
  intro hint
  let c : ℝ := Real.pi⁻¹ * (γ : ℝ)
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hbound : ∀ᶠ x in atTop,
      ‖x⁻¹‖ ≤ (5 / c) * (cauchyPDFReal x₀ γ x * x) := by
    filter_upwards [eventually_cauchyPDFReal_ge x₀ hγ,
      eventually_ge_atTop (1 : ℝ)] with x hpdf hx
    have hxpos : 0 < x := zero_lt_one.trans_le hx
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos)]
    calc
      x⁻¹ = (5 / c) * ((c / (5 * x ^ 2)) * x) := by field_simp
      _ ≤ (5 / c) * (cauchyPDFReal x₀ γ x * x) := by gcongr
  obtain ⟨a, ha⟩ := eventually_atTop.mp hbound
  have hinv : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioi a) volume := by
    refine Integrable.mono' (hint.const_mul (5 / c)).integrableOn (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact ha x hx.le
  exact not_integrableOn_Ioi_inv hinv

/-- No positive integer power is integrable under a nondegenerate Cauchy law. -/
theorem not_integrable_pow_cauchyMeasure (x₀ : ℝ) (hγ : γ ≠ 0) {k : ℕ} (hk : 0 < k) :
    ¬ Integrable (fun x : ℝ ↦ x ^ k) (cauchyMeasure x₀ γ) := by
  intro h
  have hnorm := integrable_norm_pow_of_le (μ := cauchyMeasure x₀ γ) (f := id)
    aestronglyMeasurable_id (Nat.succ_le_of_lt hk) (by simpa only [id, norm_pow] using h.norm)
  apply not_integrable_id_cauchyMeasure x₀ hγ
  exact (integrable_norm_iff aestronglyMeasurable_id).mp (by simpa using hnorm)

/-- The exponential of a nonzero multiple of the identity is not integrable under a
nondegenerate Cauchy law. -/
theorem not_integrable_exp_mul_id_cauchyMeasure (x₀ : ℝ) (hγ : γ ≠ 0) {t : ℝ}
    (ht : t ≠ 0) :
    ¬ Integrable (fun x : ℝ ↦ Real.exp (t * x)) (cauchyMeasure x₀ γ) := by
  rw [integrable_cauchyMeasure_iff x₀ hγ]
  simp only [smul_eq_mul]
  intro hint
  rcases lt_or_gt_of_ne ht with ht | ht
  · have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable
      hint
    apply not_integrable_exp_mul_cauchyPDFReal_of_pos (-x₀) hγ (neg_pos.mpr ht)
    have hpoint (x : ℝ) :
        cauchyPDFReal x₀ γ (-x) * Real.exp (t * -x) =
          cauchyPDFReal (-x₀) γ x * Real.exp (-t * x) := by
      rw [cauchyPDFReal_def, cauchyPDFReal_def]
      congr 2 <;> ring
    refine hcomp.congr (ae_of_all _ fun x ↦ ?_)
    simpa only [Function.comp_apply] using hpoint x
  · exact not_integrable_exp_mul_cauchyPDFReal_of_pos x₀ hγ ht hint

/-- The exponential integrand of a Cauchy law is integrable exactly when the scale or rate is
zero. -/
@[simp]
theorem integrable_exp_mul_id_cauchyMeasure_iff (x₀ : ℝ) (γ : ℝ≥0) (t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) (cauchyMeasure x₀ γ) ↔ γ = 0 ∨ t = 0 := by
  by_cases hγ : γ = 0
  · subst γ
    rw [cauchyMeasure_zero_scale]
    simp only [true_or, iff_true]
    exact integrable_dirac (by simp)
  simp only [hγ, false_or]
  refine ⟨fun h ↦ not_ne_iff.mp fun ht ↦ not_integrable_exp_mul_id_cauchyMeasure x₀ hγ ht h,
    fun ht ↦ ?_⟩
  subst t
  simpa only [zero_mul, Real.exp_zero] using (integrable_const (c := (1 : ℝ)) :
    Integrable (fun _ : ℝ ↦ (1 : ℝ)) (cauchyMeasure x₀ γ))

/-- The exponential-integrability domain of a nondegenerate Cauchy law is the singleton `{0}`. -/
@[simp]
theorem integrableExpSet_id_cauchyMeasure (x₀ : ℝ) (hγ : γ ≠ 0) :
    integrableExpSet id (cauchyMeasure x₀ γ) = {0} := by
  ext t
  simp [integrableExpSet, id_eq, hγ]

end Integrability

section CharFun

open scoped FourierTransform

variable {γ : ℝ≥0}

/-- Translating a Cauchy distribution changes its location parameter by the same amount. -/
@[simp]
theorem cauchyMeasure_map_add_const (x₀ y : ℝ) (γ : ℝ≥0) :
    (cauchyMeasure x₀ γ).map (· + y) = cauchyMeasure (x₀ + y) γ := by
  by_cases hγ : γ = 0
  · subst γ
    simp [cauchyMeasure_zero_scale]
  rw [cauchyMeasure_of_scale_ne_zero x₀ hγ, cauchyMeasure_of_scale_ne_zero (x₀ + y) hγ,
    Measure.map_add_right_withDensity]
  congr with x
  simp only [cauchyPDF_def, cauchyPDFReal_def, sub_sub, add_comm y]

/-- The Fourier transform of the two-sided exponential of rate `2 π γ` is the Cauchy density of
scale `γ` centred at the origin. This is `TauCeti.fourier_exp_neg_mul_abs` at the rate that makes
the Lorentzian a probability density. -/
theorem fourier_exp_neg_mul_abs_eq_cauchyPDFReal_zero_loc (hγ : γ ≠ 0) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (Real.exp (-(2 * Real.pi * γ * |x|)) : ℂ)) ξ = (cauchyPDFReal 0 γ ξ : ℂ) := by
  have hγ' : (0 : ℝ) < (γ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hγ)
  have ha : (0 : ℝ) < 2 * Real.pi * γ := mul_pos (by positivity) hγ'
  rw [fourier_exp_neg_mul_abs ha, Complex.ofReal_inj, cauchyPDFReal_def]
  field_simp
  ring

/-- **The oscillatory integral of the centred Cauchy density.** Pairing the Cauchy density of
scale `γ` against `exp (i t x)` returns the two-sided exponential `exp (-(γ * |t|))`. -/
theorem integral_exp_mul_I_mul_cauchyPDFReal_zero_loc (hγ : γ ≠ 0) (t : ℝ) :
    (∫ x : ℝ, Complex.exp ((t : ℂ) * x * Complex.I) * (cauchyPDFReal 0 γ x : ℂ))
      = (Real.exp (-((γ : ℝ) * |t|)) : ℂ) := by
  have hγ' : (0 : ℝ) < (γ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hγ)
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have ha : (0 : ℝ) < 2 * Real.pi * γ := mul_pos hπ hγ'
  have hcont : Continuous (fun x : ℝ ↦ (Real.exp (-(2 * Real.pi * γ * |x|)) : ℂ)) := by fun_prop
  have hint : Integrable (fun x : ℝ ↦ (Real.exp (-(2 * Real.pi * γ * |x|)) : ℂ)) :=
    (integrable_exp_neg_mul_abs ha).ofReal
  have hFf : 𝓕 (fun x : ℝ ↦ (Real.exp (-(2 * Real.pi * γ * |x|)) : ℂ))
      = fun ξ : ℝ ↦ (cauchyPDFReal 0 γ ξ : ℂ) :=
    funext (fourier_exp_neg_mul_abs_eq_cauchyPDFReal_zero_loc hγ)
  have hintF : Integrable (𝓕 (fun x : ℝ ↦ (Real.exp (-(2 * Real.pi * γ * |x|)) : ℂ))) := by
    rw [hFf]
    exact (integrable_cauchyPDFReal 0).ofReal
  have hinv := congrFun (hcont.fourierInv_fourier_eq hint hintF) (t / (2 * Real.pi))
  rw [hFf, Real.fourierInv_eq'] at hinv
  have habs : 2 * Real.pi * (γ : ℝ) * |t / (2 * Real.pi)| = (γ : ℝ) * |t| := by
    rw [abs_div, abs_of_pos hπ]
    field_simp
  rw [← habs, ← hinv]
  refine integral_congr_ae (.of_forall fun v ↦ ?_)
  dsimp only
  rw [smul_eq_mul]
  congr 2
  push_cast [RCLike.inner_apply, starRingEnd_apply, star_trivial]
  field_simp

private theorem charFun_cauchyMeasure_zero_loc (hγ : γ ≠ 0) (t : ℝ) :
    charFun (cauchyMeasure 0 γ) t = (Real.exp (-((γ : ℝ) * |t|)) : ℂ) := by
  rw [charFun_apply_real, integral_cauchyMeasure_eq 0 hγ]
  simpa only [Complex.real_smul, mul_comm] using
    integral_exp_mul_I_mul_cauchyPDFReal_zero_loc hγ t

/-- **The characteristic function of the Cauchy distribution.** For location `x₀` and scale `γ`
it is `t ↦ exp (t x₀ i - γ |t|)`. The formula is uniform in the scale: at `γ = 0` Mathlib's
`cauchyMeasure x₀ 0` is the Dirac mass at `x₀`, whose characteristic function is
`t ↦ exp (t x₀ i)`. -/
@[simp]
theorem charFun_cauchyMeasure (x₀ : ℝ) (γ : ℝ≥0) (t : ℝ) :
    charFun (cauchyMeasure x₀ γ) t
      = Complex.exp ((t : ℂ) * x₀ * Complex.I - ((γ : ℝ) : ℂ) * |t|) := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · rw [cauchyMeasure_zero_scale, charFun_dirac]
    simp [RCLike.inner_apply, mul_comm]
  · have hmap := cauchyMeasure_map_add_const 0 x₀ γ
    simp only [zero_add] at hmap
    rw [← hmap, charFun_map_add_const, charFun_cauchyMeasure_zero_loc hγ,
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    ring

/-- **The Cauchy family is closed under convolution.** Convolving two Cauchy laws adds their
locations and their scales, including the zero-scale Dirac laws. -/
theorem cauchyMeasure_conv_cauchyMeasure (x₁ x₂ : ℝ) (γ₁ γ₂ : ℝ≥0) :
    cauchyMeasure x₁ γ₁ ∗ cauchyMeasure x₂ γ₂ = cauchyMeasure (x₁ + x₂) (γ₁ + γ₂) := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_conv, charFun_cauchyMeasure, charFun_cauchyMeasure, charFun_cauchyMeasure,
    ← Complex.exp_add]
  push_cast
  ring_nf

end CharFun

end TauCeti.Probability

namespace ProbabilityTheory.HasLaw

open MeasureTheory TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
  {x₀ : ℝ} {γ : ℝ≥0}

/-- A random variable with a nondegenerate Cauchy law is not integrable. -/
theorem not_integrable_cauchyMeasure (hX : HasLaw X (cauchyMeasure x₀ γ) P)
    (hγ : γ ≠ 0) : ¬ Integrable X P := by
  intro hint
  apply TauCeti.Probability.not_integrable_id_cauchyMeasure x₀ hγ
  rw [← hX.map_eq, integrable_map_measure (by fun_prop) hX.aemeasurable]
  simpa only [Function.id_comp] using hint

/-- The exponential integrand of a Cauchy random variable is integrable exactly when its scale or
the exponential rate is zero. -/
theorem integrable_exp_mul_cauchyMeasure_iff (hX : HasLaw X (cauchyMeasure x₀ γ) P) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * X ω)) P ↔ γ = 0 ∨ t = 0 := by
  rw [← TauCeti.Probability.integrable_exp_mul_id_cauchyMeasure_iff x₀ γ t, ← hX.map_eq,
    integrable_map_measure (by fun_prop) hX.aemeasurable]
  rfl

/-- The exact exponential-integrability domain of a Cauchy random variable. -/
theorem integrableExpSet_cauchyMeasure (hX : HasLaw X (cauchyMeasure x₀ γ) P) :
    integrableExpSet X P = if γ = 0 then Set.univ else {0} := by
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq, hX.integrable_exp_mul_cauchyMeasure_iff]
  by_cases hγ : γ = 0 <;> simp [hγ]

/-- The expectation of a zero-scale Cauchy random variable is its location. -/
theorem integral_cauchyMeasure_zero_scale (hX : HasLaw X (cauchyMeasure x₀ 0) P) :
    ∫ ω, X ω ∂P = x₀ := by
  rw [hX.integral_eq, TauCeti.Probability.integral_id_cauchyMeasure_zero_scale]

/-- The variance of a zero-scale Cauchy random variable is zero. -/
theorem variance_cauchyMeasure_zero_scale (hX : HasLaw X (cauchyMeasure x₀ 0) P) :
    variance X P = 0 := by
  rw [hX.variance_eq, TauCeti.Probability.variance_id_cauchyMeasure_zero_scale]

/-- The moment-generating function of a zero-scale Cauchy random variable. -/
theorem mgf_cauchyMeasure_zero_scale (hX : HasLaw X (cauchyMeasure x₀ 0) P) (t : ℝ) :
    mgf X P t = Real.exp (t * x₀) := by
  rw [← TauCeti.Probability.mgf_id_cauchyMeasure_zero_scale x₀ t, ← hX.map_eq,
    mgf_map hX.aemeasurable (by fun_prop), Function.id_comp]

/-- The cumulant-generating function of a zero-scale Cauchy random variable. -/
theorem cgf_cauchyMeasure_zero_scale (hX : HasLaw X (cauchyMeasure x₀ 0) P) (t : ℝ) :
    cgf X P t = t * x₀ := by
  rw [cgf, hX.mgf_cauchyMeasure_zero_scale, Real.log_exp]

end ProbabilityTheory.HasLaw

namespace ProbabilityTheory

open TauCeti.Probability

/-- **The Cauchy family is stable under averaging.** The sample mean of a nonempty finite family
of independent Cauchy variables with common location `x₀` and scale `γ` has exactly the same law. -/
theorem iIndepFun.hasLaw_average_cauchyMeasure {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} {x₀ : ℝ} {γ : ℝ≥0}
    {X : ι → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (cauchyMeasure x₀ γ) P) :
    HasLaw (fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i, X i ω) (cauchyMeasure x₀ γ) P := by
  have := hindep.isProbabilityMeasure
  have hmeas : AEMeasurable (fun ω ↦ ∑ i, X i ω) P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ (hlaw i).aemeasurable
  refine ⟨hmeas.const_mul _, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  rw [charFun_map_mul_comp hmeas,
    hindep.charFun_map_fun_sum_eq_prod (fun i ↦ (hlaw i).aemeasurable)]
  simp only [(hlaw _).map_eq, charFun_cauchyMeasure, Finset.prod_apply, Finset.prod_const,
    Finset.card_univ, ← Complex.exp_natCast_mul]
  congr 1
  have habs : |(Fintype.card ι : ℝ)⁻¹ * t| = (Fintype.card ι : ℝ)⁻¹ * |t| := by
    rw [abs_mul, abs_of_pos (by positivity)]
  have hnc : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [habs]
  push_cast
  field_simp

/-- **The Cauchy law is attracted to itself.** If `X 0, X 1, …` are independent with the Cauchy law
of location `x₀` and scale `γ`, then `(X 0 + ⋯ + X (n - 1)) / n` converges in distribution to that
law. For `n ≥ 1` it has that law, by `ProbabilityTheory.iIndepFun.hasLaw_average_cauchyMeasure`. -/
theorem iIndepFun.tendstoInDistribution_of_hasLaw_cauchyMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {x₀ : ℝ} {γ : ℝ≥0} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (cauchyMeasure x₀ γ) P) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, X i ω) / n) atTop id
      (fun _ ↦ P) (cauchyMeasure x₀ γ) := by
  have hX (i : ℕ) : AEMeasurable (X i) P := (hlaw i).aemeasurable
  refine (tendstoInDistribution_const aemeasurable_id).congr_map (fun n ↦ by fun_prop)
    aemeasurable_id ((eventually_ne_atTop 0).mono fun n hn ↦ ?_) rfl
  have : NeZero n := ⟨hn⟩
  simpa [Finset.sum_range, div_eq_inv_mul] using ((hindep.precomp
    Fin.val_injective).hasLaw_average_cauchyMeasure fun i : Fin n ↦ hlaw i).map_eq.symm

/-- The sum of independent Cauchy variables is Cauchy, with the locations and the scales
added. -/
theorem IndepFun.hasLaw_add_cauchyMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {x₁ x₂ : ℝ} {γ₁ γ₂ : ℝ≥0} (hXY : IndepFun X Y P)
    (hX : HasLaw X (cauchyMeasure x₁ γ₁) P) (hY : HasLaw Y (cauchyMeasure x₂ γ₂) P) :
    HasLaw (X + Y) (cauchyMeasure (x₁ + x₂) (γ₁ + γ₂)) P := by
  have := hX.isProbabilityMeasure
  rw [← cauchyMeasure_conv_cauchyMeasure]
  exact hXY.hasLaw_add hX hY

end ProbabilityTheory
