/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Analysis.Calculus.Hardy.Radial.LogProfile
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.IntegralEqImproper.InnerDeriv
import TauCeti.MeasureTheory.Integral.Radial.LogPolar

/-!
# Weighted integrals of logarithmic radial profiles

For the profile `TauCeti.radialLogProfile a g`, which is `r ^ (-a) g(log r)` for `r > 0`, the
integral of the `p`-th power of the radial function `‖x‖ ^ (-a) g(log ‖x‖)` against the power weight
`‖x‖ ^ w` reduces to an integral on the line when the total exponent `-a p + w` is minus the
dimension. This evaluates both sides of the inequalities of Hardy and Rellich on the functions
showing that the constants are best possible.

On an inner product space and for differentiable `φ`, the derivative of `‖x‖ ^ (-a) φ(log ‖x‖)` at
`x ≠ 0` has norm `‖x‖ ^ (-a - 1) |φ' - a φ|(log ‖x‖)`, so its weighted integrals reduce in the same
way. If `p = 2` and both `φ` and `φ'` are square integrable, then the cross term of `(φ' - a φ)²`
integrates to zero, and the weighted Dirichlet energy is `n μ(B(0, 1)) (∫ φ'² + a² ∫ φ²)`. So in
Hardy's inequality with exponent two, the difference of the two sides at such a function is a
multiple of `∫ φ'²`.

## Main results

* `TauCeti.lintegral_radialLogProfile_norm_rpow_mul`: the integral is `n μ(B(0, 1)) ∫ |g|^p`.
* `TauCeti.lintegral_fderiv_radialLogProfile_norm_rpow_mul`: for differentiable `φ`, the integral
  for the derivative is `n μ(B(0, 1)) ∫ |φ' - a φ|^p`.
* `TauCeti.lintegral_radialLogProfile_norm_sq_mul` and
  `TauCeti.lintegral_fderiv_radialLogProfile_norm_sq_mul`: the case `p = 2`, with real integrals on
  the line, for square integrable `g`, respectively for differentiable `φ` with `φ` and `φ'` square
  integrable.
-/

public section

open MeasureTheory Metric Module
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- On a nontrivial normed space of dimension `n`, if `-a * p + w = -n`, then the integral of
`|‖x‖ ^ (-a) g(log ‖x‖)|^p ‖x‖ ^ w` is `n μ(B(0, 1)) ∫ |g|^p`. -/
theorem lintegral_radialLogProfile_norm_rpow_mul (μ : Measure E) [μ.IsAddHaarMeasure]
    {g : ℝ → ℝ} (hg : AEMeasurable g) {a p w : ℝ} (hw : -a * p + w = -(finrank ℝ E : ℝ)) :
    ∫⁻ x, ‖radialLogProfile a g ‖x‖‖ₑ ^ p * ENNReal.ofReal (‖x‖ ^ w) ∂μ =
      finrank ℝ E * μ (ball 0 1) * ∫⁻ t, ‖g t‖ₑ ^ p := by
  rw [← lintegral_rpow_mul_comp_log_norm_rpow_mul μ hg.eNorm hw]
  refine lintegral_congr_ae ?_
  filter_upwards [μ.ae_ne 0] with x hx
  rw [radialLogProfile_of_pos a g (norm_pos_iff.2 hx), eNorm_mul,
    Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]

/-- On a nontrivial normed space of dimension `n`, if `-a * 2 + w = -n` and `g` is square
integrable, then the integral of `(‖x‖ ^ (-a) g(log ‖x‖))² ‖x‖ ^ w` is `n μ(B(0, 1)) ∫ g²`. -/
theorem lintegral_radialLogProfile_norm_sq_mul (μ : Measure E) [μ.IsAddHaarMeasure]
    {g : ℝ → ℝ} (hg : MemLp g 2) {a w : ℝ} (hw : -a * 2 + w = -(finrank ℝ E : ℝ)) :
    ∫⁻ x, ‖radialLogProfile a g ‖x‖‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖x‖ ^ w) ∂μ =
      finrank ℝ E * μ (ball 0 1) * ENNReal.ofReal (∫ t, g t ^ 2) := by
  have h : Integrable fun t ↦ ‖g t‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  simp_rw [lintegral_radialLogProfile_norm_rpow_mul μ hg.aestronglyMeasurable.aemeasurable hw,
    ENNReal.rpow_two, h.lintegral_enorm_pow_eq_ofReal_integral, Real.norm_eq_abs, sq_abs]

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- On a nontrivial real inner product space of dimension `n`, if `(-a - 1) * p + w = -n` and `φ` is
differentiable, then the integral of the `p`-th power of the norm of the derivative of
`‖x‖ ^ (-a) φ(log ‖x‖)` against `‖x‖ ^ w` is `n μ(B(0, 1)) ∫ |φ' - a φ|^p`. -/
theorem lintegral_fderiv_radialLogProfile_norm_rpow_mul (μ : Measure E) [μ.IsAddHaarMeasure]
    {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {a p w : ℝ}
    (hw : (-a - 1) * p + w = -(finrank ℝ E : ℝ)) :
    ∫⁻ x, ‖fderiv ℝ (fun y : E ↦ radialLogProfile a φ ‖y‖) x‖ₑ ^ p *
        ENNReal.ofReal (‖x‖ ^ w) ∂μ =
      finrank ℝ E * μ (ball 0 1) * ∫⁻ t, ‖deriv φ t - a * φ t‖ₑ ^ p := by
  have hm : Measurable fun t ↦ ‖deriv φ t - a * φ t‖ₑ :=
    ((measurable_deriv φ).sub (hφ.continuous.measurable.const_mul a)).eNorm
  rw [← lintegral_rpow_mul_comp_log_norm_rpow_mul μ hm.aemeasurable hw]
  refine lintegral_congr_ae ?_
  filter_upwards [μ.ae_ne 0] with x hx
  rw [← ofReal_norm (fderiv ℝ _ x), norm_fderiv_radialLogProfile_norm a (hφ _) hx,
    ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg x) _), Real.eNorm_eq_ofReal_abs]

/-- On a nontrivial real inner product space of dimension `n`, if `(-a - 1) * 2 + w = -n` and the
differentiable function `φ` is square integrable together with its derivative, then the integral of
the square of the norm of the derivative of `‖x‖ ^ (-a) φ(log ‖x‖)` against `‖x‖ ^ w` is
`n μ(B(0, 1)) (∫ φ'² + a² ∫ φ²)`. -/
theorem lintegral_fderiv_radialLogProfile_norm_sq_mul (μ : Measure E) [μ.IsAddHaarMeasure]
    {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (hφ2 : MemLp φ 2) (hφ2' : MemLp (deriv φ) 2) {a w : ℝ}
    (hw : (-a - 1) * 2 + w = -(finrank ℝ E : ℝ)) :
    ∫⁻ x, ‖fderiv ℝ (fun y : E ↦ radialLogProfile a φ ‖y‖) x‖ₑ ^ (2 : ℝ) *
        ENNReal.ofReal (‖x‖ ^ w) ∂μ =
      finrank ℝ E * μ (ball 0 1) *
        ENNReal.ofReal ((∫ t, deriv φ t ^ 2) + a ^ 2 * ∫ t, φ t ^ 2) := by
  have hm : MemLp (fun t ↦ deriv φ t - a * φ t) 2 := hφ2'.sub (hφ2.const_mul a)
  have h : Integrable fun t ↦ ‖deriv φ t - a * φ t‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
  have h2 := integral_norm_deriv_sub_smul_sq hφ hφ2 hφ2' a
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs] at h2
  simp_rw [lintegral_fderiv_radialLogProfile_norm_rpow_mul μ hφ hw, ENNReal.rpow_two,
    h.lintegral_enorm_pow_eq_ofReal_integral, Real.norm_eq_abs, sq_abs, h2]

end InnerProductSpace

end TauCeti
