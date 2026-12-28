/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Basic.Complex.OfRealSub

/-!
# Symmetric integrals of the Cauchy kernel on the line

For `z` off the real axis, the Cauchy kernel `t ↦ (t - z)⁻¹` decays only like `t⁻¹` and is not
integrable on `ℝ`, but its integrals over the symmetric intervals `[-R, R]` converge to
`π i sign (Im z)` as `R → ∞` (`TauCeti.tendsto_integral_inv_ofReal_sub`).
-/

public section

open Complex Filter Topology

namespace TauCeti

/-- Taking the factor `R` out of the logarithms in the integral of the Cauchy kernel over
`[-R, R]` leaves logarithms near the points `1` and `-1`. -/
private theorem integral_inv_ofReal_sub_eq_log_sub_log {z : ℂ} (hz : z.im ≠ 0) {R : ℝ}
    (hR : 0 < R) : ∫ t in (-R)..R, ((t : ℂ) - z)⁻¹ = log (1 - z / R) - log (-1 - z / R) := by
  have hcont : Continuous fun t : ℝ ↦ ((t : ℂ) - z)⁻¹ :=
    (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) - z).inv₀ (ofReal_sub_ne_zero_of_im_ne_zero hz)
  have hderiv (t : ℝ) : HasDerivAt (fun t : ℝ ↦ log ((t : ℂ) - z)) ((t : ℂ) - z)⁻¹ t := by
    have h : HasDerivAt (fun w : ℂ ↦ w - z) 1 (t : ℂ) := (hasDerivAt_id _).sub_const z
    simpa using (h.clog (mem_slitPlane_iff.2 (.inr (by simpa using hz)))).comp_ofReal
  have hR₀ : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
  have h (σ : ℝ) : log (((σ * R : ℝ) : ℂ) - z) = Real.log R + log (σ - z / R) := by
    rw [← log_ofReal_mul hR]
    · congr 1
      rw [mul_sub, mul_div_cancel₀ _ hR₀, ofReal_mul, mul_comm (σ : ℂ)]
    · exact fun h0 ↦ hz (by simpa [div_ofReal_im, hR.ne'] using congrArg Complex.im h0)
  have h₁ := h 1
  have h₂ := h (-1)
  simp only [one_mul, neg_mul, ofReal_one, ofReal_neg] at h₁ h₂
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
    (hcont.intervalIntegrable _ _), ofReal_neg, h₁, h₂]
  ring

/-- For `z` off the real axis, the integrals of the Cauchy kernel `t ↦ (t - z)⁻¹` over `[-R, R]`
converge to `π i sign (Im z)` as `R → ∞`. -/
theorem tendsto_integral_inv_ofReal_sub {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun R : ℝ ↦ ∫ t in (-R)..R, ((t : ℂ) - z)⁻¹) atTop
      (𝓝 (Real.pi * I * Real.sign z.im)) := by
  have hw : Tendsto (fun R : ℝ ↦ z / R) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      ((continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero).const_mul z
  have hone : Tendsto (fun R : ℝ ↦ log (1 - z / R)) atTop (𝓝 0) := by
    have h : Tendsto (fun R : ℝ ↦ 1 - z / R) atTop (𝓝 1) := by
      simpa using hw.const_sub 1
    simpa [Function.comp_def] using (continuousAt_clog one_mem_slitPlane).tendsto.comp h
  have hneg : Tendsto (fun R : ℝ ↦ -1 - z / R) atTop (𝓝 (-1)) := by
    simpa using hw.const_sub (-1)
  have hneg_im (R : ℝ) : (-1 - z / R).im = -z.im / R := by simp [div_ofReal_im, neg_div]
  have hlim : Tendsto (fun R : ℝ ↦ log (-1 - z / R)) atTop
      (𝓝 (-(Real.pi * I * Real.sign z.im))) := by
    rcases hz.lt_or_gt with hz | hz
    · have h := (tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z := -1) (by simp)
        (by simp)).comp (tendsto_nhdsWithin_iff.2 ⟨hneg, ?_⟩)
      · simpa [Function.comp_def, Real.sign_of_neg hz] using h
      · filter_upwards [eventually_gt_atTop 0] with R hR
        exact (hneg_im R).symm ▸ (div_pos (neg_pos.2 hz) hR).le
    · have h := (tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero (z := -1) (by simp)
        (by simp)).comp (tendsto_nhdsWithin_iff.2 ⟨hneg, ?_⟩)
      · simpa [Function.comp_def, Real.sign_of_pos hz] using h
      · filter_upwards [eventually_gt_atTop 0] with R hR
        exact (hneg_im R).symm ▸ div_neg_of_neg_of_pos (neg_neg_iff_pos.2 hz) hR
  have h := hone.sub hlim
  rw [zero_sub, neg_neg] at h
  refine h.congr' ((eventually_gt_atTop 0).mono fun R hR ↦ ?_)
  exact (integral_inv_ofReal_sub_eq_log_sub_log hz hR).symm

end TauCeti
