/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Bivariate.Basic
public import TauCeti.Probability.Distributions.Gaussian.Bivariate.PDF
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Plackett's identity for the bivariate normal distribution function

Write `φ` and `Φ` for the standard normal density and distribution function. For `|ρ| < 1`,
the integral of `φ(x) Φ((k - ρx) / √(1 - ρ²))` over `x ≤ h` gives the bivariate normal
distribution function at `(h, k)`. Plackett's identity says that its derivative in the
correlation `ρ` equals the joint density at the corner `(h, k)`. In particular, the derivative
is positive for every pair of finite thresholds.

## Main declarations

* `TauCeti.Probability.hasDerivAt_integral_Iic_gaussianPDFReal_mul_cdf_gaussianReal`
  gives Plackett's identity in integral form.
* `TauCeti.Probability.hasDerivAt_bivariateNormalCdf` gives the correlation derivative
  of the distribution function for `|ρ| < 1`.

## References

* R. L. Plackett, *A reduction formula for normal multivariate integrals*,
  Biometrika **41** (1954), 351–360.
* C. Meyer, *The bivariate normal copula*, arXiv:0912.2816v1, eq. (2.5), attributed to Plackett.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Real Topology

namespace TauCeti.Probability

/-- The correlation derivative of the conditional integral's integrand is the first
spatial derivative of the joint density. -/
private theorem hasDerivAt_plackett_integrand {ρ : ℝ} (hρ : |ρ| < 1) (x k : ℝ) :
    HasDerivAt (fun r ↦ gaussianPDFReal 0 1 x *
      cdf (gaussianReal 0 1) ((k - r * x) / √(1 - r ^ 2)))
      (bivariateNormalPDFReal ρ x k * ((ρ * k - x) / (1 - ρ ^ 2))) ρ := by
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
  rw [bivariateNormalPDFReal_eq_mul_gaussianPDFReal_div]
  convert ((hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).comp ρ ha).const_mul
    (gaussianPDFReal 0 1 x) using 1
  · simp only [Function.comp_def]
  · field_simp

/-- Away from the singular correlations, a Gaussian weight times an affine function of
`|x|` dominates the derivative uniformly in the correlation. -/
private theorem norm_plackett_integrand_deriv_le {r b : ℝ} (hb : 0 < b) (hr : b ≤ 1 - r ^ 2)
    (x k : ℝ) :
    ‖bivariateNormalPDFReal r x k * ((r * k - x) / (1 - r ^ 2))‖ ≤
      gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 0 / √b * ((|k| + |x|) / b) := by
  have hd := hb.trans_le hr
  have hr' := (sq_lt_one_iff_abs_lt_one _).mp (sub_pos.mp hd)
  have hsub : |r * k - x| ≤ |k| + |x| := by
    refine (abs_sub _ _).trans (add_le_add_left ?_ _)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hr'.le
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (bivariateNormalPDFReal_pos_iff.mpr hr'),
    abs_div, abs_of_pos hd, bivariateNormalPDFReal_eq_mul_gaussianPDFReal_div]
  have hx := gaussianPDFReal_nonneg 0 1 x
  have h0 := gaussianPDFReal_nonneg 0 1 0
  gcongr
  exact gaussianPDFReal_le_self _ _ _

/-- **Plackett's identity in integral form.** For `|ρ| < 1`, differentiating the standard
bivariate normal integral in the correlation yields the joint density at `(h, k)`. -/
theorem hasDerivAt_integral_Iic_gaussianPDFReal_mul_cdf_gaussianReal {ρ : ℝ} (hρ : |ρ| < 1)
    (h k : ℝ) :
    HasDerivAt (fun r ↦ ∫ x in Iic h, gaussianPDFReal 0 1 x *
      cdf (gaussianReal 0 1) ((k - r * x) / √(1 - r ^ 2))) (bivariateNormalPDFReal ρ h k) ρ := by
  let F (r x : ℝ) := gaussianPDFReal 0 1 x *
    cdf (gaussianReal 0 1) ((k - r * x) / √(1 - r ^ 2))
  let F' (r x : ℝ) := bivariateNormalPDFReal r x k * ((r * k - x) / (1 - r ^ 2))
  have hi (r : ℝ) : IntegrableOn (F r) (Iic h) := by
    have hc := (gaussianReal 0 1).memLp_cdf_comp (μ := gaussianReal 0 1)
      (f := fun x ↦ (k - r * x) / √(1 - r ^ 2)) (by fun_prop) 1
    apply Integrable.integrableOn
    simpa only [F, Function.comp_apply, smul_eq_mul] using
      (integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero).mp
        (memLp_one_iff_integrable.mp hc)
  have hc : Continuous (fun x ↦ bivariateNormalPDFReal ρ x k) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_bivariateNormalPDFReal_left ρ x k).continuousAt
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
  rw [integral_Iic_of_hasDerivAt_of_tendsto'
    (fun x _ ↦ hasDerivAt_bivariateNormalPDFReal_left ρ x k)
    hint ((tendsto_bivariateNormalPDFReal_left_cocompact ρ k).mono_left atBot_le_cocompact),
    sub_zero] at hderiv
  exact hderiv

/-- **Plackett's identity.** For `|ρ| < 1`, the derivative in the correlation is the
joint density `bivariateNormalPDFReal ρ h k` at `(h, k)`. -/
theorem hasDerivAt_bivariateNormalCdf {ρ : ℝ} (hρ : |ρ| < 1) (h k : ℝ) :
    HasDerivAt (fun r ↦ bivariateNormalCdf r h k) (bivariateNormalPDFReal ρ h k) ρ := by
  apply (hasDerivAt_integral_Iic_gaussianPDFReal_mul_cdf_gaussianReal hρ h k).congr_of_eventuallyEq
  filter_upwards [(continuous_abs.tendsto ρ).eventually_lt_const hρ] with r hr
  exact bivariateNormalCdf_eq_integral hr h k

end TauCeti.Probability
