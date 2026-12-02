/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Function
import TauCeti.Analysis.Convolution.Young

/-!
# Horizontal contraction of the half-plane Poisson integral

At a positive height, the half-plane Poisson integral is convolution with the
corresponding Poisson kernel on the real line. Its mass is one, so Young's inequality
gives a contraction on `L^p` for `1 ≤ p ≤ ∞`.
-/

public section

open Complex MeasureTheory ContinuousLinearMap
open scoped ENNReal Convolution

namespace TauCeti

/-- The Poisson integral on a horizontal line is convolution with the centered kernel. -/
theorem upperHalfPlanePoissonIntegralFun_add_mul_I_eq_convolution (h : ℝ → ℂ) (y : ℝ) :
    (fun x : ℝ ↦ upperHalfPlanePoissonIntegralFun h (x + y * I)) =
      (upperHalfPlanePoissonKernel (y * I) ⋆[lsmul ℝ ℝ, volume] h) := by
  rw [← convolution_flip]
  funext x
  rw [upperHalfPlanePoissonIntegralFun_def, convolution_def]
  apply integral_congr_ae
  filter_upwards with t
  have hk : upperHalfPlanePoissonKernel (x + y * I) t =
      upperHalfPlanePoissonKernel (y * I) (x - t) := by
    rw [upperHalfPlanePoissonKernel_add_mul_I_eq]
    have h0 := upperHalfPlanePoissonKernel_add_mul_I_eq 0 y (x - t)
    rw [ofReal_zero, zero_add, sub_zero] at h0
    rw [h0, ← neg_sub x t, neg_sq]
  rw [hk, flip_apply, lsmul_apply]

/-- The Poisson integral is an `L^p) contraction on each line above the real axis. -/
theorem eLpNorm_upperHalfPlanePoissonIntegralFun_add_mul_I_le {h : ℝ → ℂ}
    (hh : AEStronglyMeasurable h) {p : ℝ≥0∞} (hp : 1 ≤ p) {y : ℝ} (hy : 0 < y) :
    eLpNorm (fun x : ℝ ↦ upperHalfPlanePoissonIntegralFun h (x + y * I)) p volume ≤
      eLpNorm h p volume := by
  let k := upperHalfPlanePoissonKernel (y * I)
  have hyim : 0 < ((y : ℂ) * I).im := by simpa only [mul_I_im, ofReal_re] using hy
  have hk := isPoissonFinite_volume.integrable_upperHalfPlanePoissonKernel (y * I)
  have hkmass : eLpNorm k 1 volume = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm hk.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hk]
    have hknorm (x : ℝ) : ‖k x‖ = k x :=
      Real.norm_of_nonneg (upperHalfPlanePoissonKernel_nonneg hyim.le x)
    simp only [hknorm, k, integral_upperHalfPlanePoissonKernel hyim, ENNReal.ofReal_one]
  have hsmul : ‖(lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)‖ₑ = 1 := by
    rw [← ofReal_norm, opNorm_lsmul, ENNReal.ofReal_one]
  dsimp only [k] at hkmass
  rw [upperHalfPlanePoissonIntegralFun_add_mul_I_eq_convolution]
  simpa only [hsmul, hkmass, one_mul] using
    eLpNorm_convolution_le (lsmul ℝ ℝ) hk.aestronglyMeasurable hh hp

end TauCeti
