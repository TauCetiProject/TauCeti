/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.PDE.HeatKernel.GaussWeierstrass
public import TauCeti.Analysis.PDE.HeatKernel.Planar
public import TauCeti.MeasureTheory.Integral.Kernel.Duhamel
import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential.Gaussian
import TauCeti.Analysis.SpecialFunctions.Integrals.Sqrt.Quadratic
import TauCeti.Probability.Distributions.Gaussian.ChapmanKolmogorov

/-!
# The heat flow of a measure and its Duhamel integrands

The flow `TauCeti.kernelFlow` of a measure under the heat kernel is its Gauss–Weierstrass integral
`TauCeti.gaussWeierstrass`; for the kernel of `∂ₜ = ½ ∂ₓ²` on the line time runs at half speed.

Let `ς` be a finite measure, with an arbitrary singular part, and let `u` be its heat flow. We show
that the Duhamel integrand of `u` on the line, and the Duhamel integral of `u` on the plane, are
square integrable at every point. The heat kernels are `gaussianPDFReal 0 t.toNNReal`, for
`∂ₜ = ½ ∂ₓ²` on the line, and `TauCeti.planarHeatKernel α t`, for `∂ₜ = ½ (α ∂₁² + ∂₂²)` on the
plane. In both cases the square integral over `y` of a product of the kernels at the times `t - s`
and `s` is bounded by a multiple of a power of the arcsine weight `(s (t - s))^(-1/2)`, whose
integral over `(0, t)` is `π`.

## Main results

* `TauCeti.kernelFlow_heatKernel` and `TauCeti.kernelFlow_gaussianPDFReal`: the flows of a measure
  under `heatKernel` and under `gaussianPDFReal 0 t.toNNReal` as Gauss–Weierstrass integrals.
* `TauCeti.memLp_two_duhamelIntegral_kernelFlow_planarHeatKernel`: the Duhamel integral of the
  planar heat flow of a finite measure is square integrable.
* `TauCeti.memLp_two_duhamelIntegrand_kernelFlow_gaussianPDFReal`: the Duhamel integrand of the heat
  flow of a finite measure on the line is square integrable on space-time.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace TauCeti

/-- The flow of a measure under the heat kernel is its Gauss–Weierstrass integral. -/
theorem kernelFlow_heatKernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (ς : Measure E) (z : E × ℝ) :
    kernelFlow heatKernel ς z = gaussWeierstrass ς z.2 z.1 := by
  rw [kernelFlow_def, gaussWeierstrass_def]

/-- The heat flow of a measure on the line for `∂ₜ = ½ ∂ₓ²`, at time `t`, is its Gauss–Weierstrass
integral at time `t / 2`. For `t ≤ 0` both sides are `0`. -/
theorem kernelFlow_gaussianPDFReal (ς : Measure ℝ) (z : ℝ × ℝ) :
    kernelFlow (fun t x ↦ gaussianPDFReal 0 t.toNNReal x) ς z =
      gaussWeierstrass ς (z.2 / 2) z.1 := by
  rw [kernelFlow_def, gaussWeierstrass_def]
  congr 1 with y
  rcases le_or_gt z.2 0 with hz | hz
  · have h : (4 * π * (z.2 / 2)) ^ (-(1 : ℝ) / 2) = 0 := by
      rw [rpow_def_of_nonpos (by nlinarith [pi_pos])]
      split_ifs with h₀ h₁
      · norm_num at h₁
      · rfl
      · rw [show -(1 : ℝ) / 2 * π = -(π / 2) by ring, cos_neg, cos_pi_div_two, mul_zero]
    simp [toNNReal_of_nonpos hz, heatKernel_real_apply, h]
  · have h := heatKernel_real_eq_gaussianPDFReal (z.2 / 2).toNNReal (z.1 - y)
    rw [coe_toNNReal _ (half_pos hz).le] at h
    rw [h]
    congr 1
    ext
    simp [coe_toNNReal _ hz.le, coe_toNNReal _ (half_pos hz).le, mul_div_cancel₀]

/-- **The Duhamel integral of the planar heat flow is square integrable**, at every point and for
every finite initial measure. Its integrability, at almost every point, is
`TauCeti.ae_integrable_duhamelIntegral_kernelFlow`. -/
theorem memLp_two_duhamelIntegral_kernelFlow_planarHeatKernel (α : ℝ) (ς : Measure (ℝ × ℝ))
    [IsFiniteMeasure ς] (z : (ℝ × ℝ) × ℝ) :
    MemLp (duhamelIntegral (planarHeatKernel α) (kernelFlow (planarHeatKernel α) ς) z) 2 := by
  rcases le_or_gt α 0 with hα | hα
  · simp [funext (duhamelIntegral_def _ _ z), hα]
  rcases le_or_gt z.2 0 with hz | hz
  · simp [hz]
  let A (c : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((4 * π * c)⁻¹ * (√(π * (c * z.2)))⁻¹)
  let a (s : ℝ) : ℝ≥0∞ := ENNReal.ofReal (√(s * (z.2 - s)))⁻¹
  have ha : ∫⁻ s in Ioo 0 z.2, a s = ENNReal.ofReal π := by
    simpa only [sub_zero, one_div] using lintegral_Ioo_one_div_sqrt_mul_sub_mul_sub hz
  refine memLp_two_duhamelIntegral_kernelFlow (by fun_prop)
    (N := fun s ↦ A α * a s * (A 1 * a s)) (fun s _ w ↦ ?_) ?_
  · have hm (c x w : ℝ) : Measurable fun y ↦
        ‖gaussianPDFReal 0 (c * (z.2 - s)).toNNReal (x - y) *
          gaussianPDFReal 0 (c * s).toNNReal (y - w)‖ₑ ^ 2 := by
      fun_prop
    have h (y : ℝ × ℝ) :
        ‖planarHeatKernel α (z.2 - s) (z.1 - y) * planarHeatKernel α s (y - w)‖ₑ ^ 2 =
          ‖gaussianPDFReal 0 (α * (z.2 - s)).toNNReal (z.1.1 - y.1) *
              gaussianPDFReal 0 (α * s).toNNReal (y.1 - w.1)‖ₑ ^ 2 *
            ‖gaussianPDFReal 0 (1 * (z.2 - s)).toNNReal (z.1.2 - y.2) *
              gaussianPDFReal 0 (1 * s).toNNReal (y.2 - w.2)‖ₑ ^ 2 := by
      simp only [planarHeatKernel_def, Prod.fst_sub, Prod.snd_sub, one_mul, ← mul_pow,
        ← eNorm_mul, mul_mul_mul_comm]
    simp only [h]
    rw [Measure.volume_eq_prod, lintegral_prod_mul (hm _ _ _).aemeasurable (hm _ _ _).aemeasurable]
    exact mul_le_mul'
      (Probability.lintegral_eNorm_gaussianPDFReal_sub_mul_gaussianPDFReal_sub_sq_le hα.le _ _ _ _)
      (Probability.lintegral_eNorm_gaussianPDFReal_sub_mul_gaussianPDFReal_sub_sq_le
        zero_le_one _ _ _ _)
  · -- The square root of the bound is a constant times the arcsine weight.
    have h (s : ℝ) : (A α * a s * (A 1 * a s)) ^ (1 / 2 : ℝ) = (A α * A 1) ^ (1 / 2 : ℝ) * a s := by
      rw [mul_mul_mul_comm, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← sq (a s), one_div]
      exact congrArg _ (ENNReal.pow_rpow_inv_natCast two_ne_zero _)
    simp only [h]
    rw [lintegral_const_mul' _ _ (by finiteness), ha]
    finiteness

/-- **The Duhamel integrand of the heat flow on the line is square integrable** on space-time, at
every point and for every finite initial measure. Its integrability, at almost every point, is
`TauCeti.ae_integrable_duhamelIntegrand_kernelFlow`. -/
theorem memLp_two_duhamelIntegrand_kernelFlow_gaussianPDFReal (ς : Measure ℝ) [IsFiniteMeasure ς]
    (z : ℝ × ℝ) :
    MemLp (duhamelIntegrand (fun t x ↦ gaussianPDFReal 0 t.toNNReal x)
      (kernelFlow (fun t x ↦ gaussianPDFReal 0 t.toNNReal x) ς) z) 2
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  rcases le_or_gt z.2 0 with hz | hz
  · simp [hz]
  refine memLp_two_duhamelIntegrand_kernelFlow (by fun_prop)
    (fun s _ w ↦ by
      simpa only [one_mul] using
        Probability.lintegral_eNorm_gaussianPDFReal_sub_mul_gaussianPDFReal_sub_sq_le
          zero_le_one s z.2 z.1 w) ?_
  have ha := lintegral_Ioo_one_div_sqrt_mul_sub_mul_sub hz
  simp only [sub_zero, one_div] at ha
  rw [lintegral_const_mul' _ _ (by finiteness), ha]
  finiteness

end TauCeti
