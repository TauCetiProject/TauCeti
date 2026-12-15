/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Cdf
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Plackett's identity for the bivariate normal integral

Write `φ` and `Φ` for the standard normal density and distribution function. For `|ρ| < 1`,
the integral of `φ(x) Φ((k - ρx) / √(1 - ρ²))` over `x ≤ h` gives the bivariate normal
distribution function at `(h, k)`. Plackett's identity says that its derivative in the
correlation `ρ` equals the joint density at the corner `(h, k)`. In particular, the derivative
is positive for every pair of finite thresholds.

## Main declarations

* `TauCeti.Probability.bivariateNormalPDF` is the density of the standard bivariate normal law.
* `TauCeti.Probability.hasDerivAt_integral_Iic_gaussianPDFReal_mul_cdf_gaussianReal`
  gives Plackett's identity in integral form.

## References

* C. Meyer, *The bivariate normal copula*, arXiv:0912.2816v1, eq. (2.5), attributed to Plackett.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Real Topology

namespace TauCeti.Probability

/-- The density at `(h, k)` of the centred bivariate normal law with unit variances and
correlation `ρ` for `|ρ| < 1`. The formula returns zero for `1 ≤ |ρ|`. -/
def bivariateNormalPDF (ρ h k : ℝ) : ℝ :=
  Real.exp (-(h ^ 2 - 2 * ρ * h * k + k ^ 2) / (2 * (1 - ρ ^ 2))) /
    (2 * π * √(1 - ρ ^ 2))

/-- The explicit formula for the standard bivariate normal density. -/
theorem bivariateNormalPDF_def (ρ h k : ℝ) :
    bivariateNormalPDF ρ h k =
      Real.exp (-(h ^ 2 - 2 * ρ * h * k + k ^ 2) / (2 * (1 - ρ ^ 2))) /
        (2 * π * √(1 - ρ ^ 2)) := (rfl)

/-- The bivariate normal density is positive precisely for nonsingular correlations. -/
@[simp]
theorem bivariateNormalPDF_pos_iff {ρ h k : ℝ} : 0 < bivariateNormalPDF ρ h k ↔ |ρ| < 1 := by
  rw [bivariateNormalPDF_def, div_pos_iff_of_pos_left (Real.exp_pos _),
    mul_pos_iff_of_pos_left (by positivity), Real.sqrt_pos, sub_pos, sq_lt_one_iff_abs_lt_one]

/-- Factor the joint density into the first marginal density and the conditional density
of the second coordinate given the first. -/
theorem bivariateNormalPDF_eq_mul_gaussianPDFReal_div (ρ h k : ℝ) :
    bivariateNormalPDF ρ h k = gaussianPDFReal 0 1 h *
      gaussianPDFReal 0 1 ((k - ρ * h) / √(1 - ρ ^ 2)) / √(1 - ρ ^ 2) := by
  rw [bivariateNormalPDF_def]
  by_cases hρ : |ρ| < 1
  · have hd := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hρ)
    have he : -(h ^ 2 - 2 * ρ * h * k + k ^ 2) / (2 * (1 - ρ ^ 2)) =
        -(h ^ 2 / 2) + -(((k - ρ * h) / √(1 - ρ ^ 2)) ^ 2 / 2) := by
      rw [div_pow, Real.sq_sqrt_one_sub_sq hρ.le]
      field_simp
      ring
    rw [he, Real.exp_add, exp_neg_sq_div_two_eq_mul_gaussianPDFReal,
      exp_neg_sq_div_two_eq_mul_gaussianPDFReal, mul_mul_mul_comm,
      Real.mul_self_sqrt (by positivity)]
    field_simp
  · have hd := (one_le_sq_iff_one_le_abs ρ).mpr (le_of_not_gt hρ)
    simp [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hd)]

/-- The partial derivative of the joint density in its first spatial coordinate. -/
theorem hasDerivAt_bivariateNormalPDF_left (ρ h k : ℝ) :
    HasDerivAt (fun x ↦ bivariateNormalPDF ρ x k)
      (bivariateNormalPDF ρ h k * ((ρ * k - h) / (1 - ρ ^ 2))) h := by
  simp only [bivariateNormalPDF_def]
  have hx := hasDerivAt_id' h
  have hq := ((hx.fun_pow 2).sub ((hx.const_mul (2 * ρ)).mul_const k)).add_const (k ^ 2)
  convert (hq.fun_neg.div_const (2 * (1 - ρ ^ 2))).exp.div_const
    (2 * π * √(1 - ρ ^ 2)) using 1
  simp only [Pi.sub_apply, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The joint density tends to zero as the first coordinate escapes to infinity. -/
theorem tendsto_bivariateNormalPDF_left_cocompact (ρ k : ℝ) :
    Tendsto (fun x ↦ bivariateNormalPDF ρ x k) (cocompact ℝ) (𝓝 0) := by
  simp only [bivariateNormalPDF_eq_mul_gaussianPDFReal_div, div_eq_mul_inv]
  apply Tendsto.zero_mul_isBoundedUnder_le
  · refine (tendsto_gaussianPDFReal_cocompact 0 1).zero_mul_isBoundedUnder_le
      (isBoundedUnder_of_eventually_le (a := gaussianPDFReal 0 1 0)
        (Eventually.of_forall fun x ↦ ?_))
    rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    exact gaussianPDFReal_le_self _ _ _
  · exact isBoundedUnder_const

/-- The correlation derivative of the conditional integral's integrand is the first
spatial derivative of the joint density. -/
private theorem hasDerivAt_plackett_integrand {ρ : ℝ} (hρ : |ρ| < 1) (x k : ℝ) :
    HasDerivAt (fun r ↦ gaussianPDFReal 0 1 x *
      cdf (gaussianReal 0 1) ((k - r * x) / √(1 - r ^ 2)))
      (bivariateNormalPDF ρ x k * ((ρ * k - x) / (1 - ρ ^ 2))) ρ := by
  have hd := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hρ)
  have hs := Real.sqrt_pos.mpr hd
  have ha : HasDerivAt (fun r ↦ (k - r * x) / √(1 - r ^ 2))
      ((ρ * k - x) / (√(1 - ρ ^ 2) * (1 - ρ ^ 2))) ρ := by
    have hr := hasDerivAt_id' ρ
    convert ((hr.mul_const x).const_sub k).div
      (((hr.fun_pow 2).const_sub 1).sqrt hd.ne') hs.ne' using 1
    field_simp
    rw [Real.sq_sqrt_one_sub_sq hρ.le]
    ring
  rw [bivariateNormalPDF_eq_mul_gaussianPDFReal_div]
  convert ((hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).comp ρ ha).const_mul
    (gaussianPDFReal 0 1 x) using 1
  · simp only [Function.comp_def]
  · field_simp

/-- Away from the singular correlations, a Gaussian weight times an affine function of
`|x|` dominates the derivative uniformly in the correlation. -/
private theorem norm_plackett_integrand_deriv_le {r b : ℝ} (hb : 0 < b) (hr : b ≤ 1 - r ^ 2)
    (x k : ℝ) :
    ‖bivariateNormalPDF r x k * ((r * k - x) / (1 - r ^ 2))‖ ≤
      gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 0 / √b * ((|k| + |x|) / b) := by
  have hd := hb.trans_le hr
  have hr' := (sq_lt_one_iff_abs_lt_one _).mp (sub_pos.mp hd)
  have hsub : |r * k - x| ≤ |k| + |x| := by
    refine (abs_sub _ _).trans (add_le_add_left ?_ _)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hr'.le
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (bivariateNormalPDF_pos_iff.mpr hr'),
    abs_div, abs_of_pos hd, bivariateNormalPDF_eq_mul_gaussianPDFReal_div]
  have hx := gaussianPDFReal_nonneg 0 1 x
  have h0 := gaussianPDFReal_nonneg 0 1 0
  gcongr
  exact gaussianPDFReal_le_self _ _ _

/-- **Plackett's identity in integral form.** For `|ρ| < 1`, differentiating the standard
bivariate normal integral in the correlation yields the joint density at `(h, k)`. -/
theorem hasDerivAt_integral_Iic_gaussianPDFReal_mul_cdf_gaussianReal {ρ : ℝ} (hρ : |ρ| < 1)
    (h k : ℝ) :
    HasDerivAt (fun r ↦ ∫ x in Iic h, gaussianPDFReal 0 1 x *
      cdf (gaussianReal 0 1) ((k - r * x) / √(1 - r ^ 2))) (bivariateNormalPDF ρ h k) ρ := by
  let F (r x : ℝ) := gaussianPDFReal 0 1 x *
    cdf (gaussianReal 0 1) ((k - r * x) / √(1 - r ^ 2))
  let F' (r x : ℝ) := bivariateNormalPDF r x k * ((r * k - x) / (1 - r ^ 2))
  have hi (r : ℝ) : IntegrableOn (F r) (Iic h) := by
    have hc := (gaussianReal 0 1).memLp_cdf_comp (μ := gaussianReal 0 1)
      (f := fun x ↦ (k - r * x) / √(1 - r ^ 2)) (by fun_prop) 1
    apply Integrable.integrableOn
    simpa only [F, Function.comp_apply, smul_eq_mul] using
      (integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero).mp
        (memLp_one_iff_integrable.mp hc)
  have hc : Continuous (fun x ↦ bivariateNormalPDF ρ x k) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_bivariateNormalPDF_left ρ x k).continuousAt
  have hm' : Continuous (F' ρ) := hc.mul ((continuous_const.sub continuous_id').div_const _)
  -- Keep the conditional variance above a fixed positive threshold near ρ.
  obtain ⟨b, hb, hbρ⟩ := exists_between (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hρ))
  have hs : {r : ℝ | b < 1 - r ^ 2} ∈ 𝓝 ρ :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds hbρ
  have hbound : Integrable (fun x ↦ gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 0 / √b *
      ((|k| + |x|) / b)) := by
    have hi' := (integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero).mp
      ((integrable_const |k|).add (integrable_abs_gaussianReal 0 1))
    convert hi'.mul_const (gaussianPDFReal 0 1 0 / √b / b) using 1
    funext x
    simp only [Pi.add_apply, smul_eq_mul]
    ring
  obtain ⟨hint, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Iic h)) (F := F) (F' := F') hs
    (Eventually.of_forall fun r ↦ (hi r).aestronglyMeasurable) (hi ρ)
    hm'.aestronglyMeasurable
    (ae_of_all _ fun x r hr ↦ norm_plackett_integrand_deriv_le hb (le_of_lt hr) x k)
    hbound.integrableOn (ae_of_all _ fun x r hr ↦ hasDerivAt_plackett_integrand
      ((sq_lt_one_iff_abs_lt_one r).mp (sub_pos.mp (hb.trans hr))) x k)
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ ↦ hasDerivAt_bivariateNormalPDF_left ρ x k)
    hint ((tendsto_bivariateNormalPDF_left_cocompact ρ k).mono_left atBot_le_cocompact),
    sub_zero] at hderiv
  exact hderiv

end TauCeti.Probability
