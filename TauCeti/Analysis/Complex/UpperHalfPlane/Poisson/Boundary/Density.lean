/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Boundary.Function
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Function

/-!
# Bounded holomorphic functions continuous up to the boundary

Let `G` be bounded on the closed upper half-plane, holomorphic on the open one and continuous on
the closed one, with `Im G ≥ 0` on the real axis. Then `Im G` is the Poisson integral of the
measure `Im G(x) dx`, which is Poisson-finite. This identifies the measure of the Poisson
representation of `Im G` when the boundary values are attained continuously.

## Main results

* `TauCeti.isPoissonFinite_withDensity_im_of_continuousOn`: the measure `Im G(x) dx` is
  Poisson-finite.
* `TauCeti.im_eq_upperHalfPlanePoissonIntegral_withDensity_of_continuousOn`:
  `Im G(z) = P[Im G(x) dx](z)` on the upper half-plane.
-/

public section

open Complex Filter MeasureTheory Set
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

variable {G : ℂ → ℂ} {S : ℝ}

/-- A function continuous on the closed upper half-plane is continuous on the real axis. -/
private theorem continuous_comp_ofReal_of_continuousOn (hc : ContinuousOn G {z : ℂ | 0 ≤ z.im}) :
    Continuous fun x : ℝ ↦ G x :=
  hc.comp_continuous continuous_ofReal fun _ ↦ by simp

/-- If `G` is bounded by `S` on the closed upper half-plane and continuous there, then `Im G` on
the real axis is integrable for the Poisson measure. -/
private theorem integrable_im_of_continuousOn (hc : ContinuousOn G {z : ℂ | 0 ≤ z.im})
    (hS : ∀ z : ℂ, 0 ≤ z.im → ‖G z‖ ≤ S) :
    Integrable (fun x : ℝ ↦ (G x).im) upperHalfPlanePoissonMeasure :=
  Integrable.of_bound
    (continuous_im.comp (continuous_comp_ofReal_of_continuousOn hc)).aestronglyMeasurable S
    (.of_forall fun x ↦ (Real.norm_eq_abs _ ▸ abs_im_le_norm _).trans (hS x (by simp)))

/-- **The boundary measure is Poisson-finite.** If `G` is bounded on the closed upper half-plane
and continuous there, with `Im G ≥ 0` on the real axis, then `Im G(x) dx` is Poisson-finite. -/
theorem isPoissonFinite_withDensity_im_of_continuousOn (hc : ContinuousOn G {z : ℂ | 0 ≤ z.im})
    (hS : ∀ z : ℂ, 0 ≤ z.im → ‖G z‖ ≤ S) (hpos : ∀ x : ℝ, 0 ≤ (G x).im) :
    IsPoissonFinite (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (G x).im) := by
  have h := isPoissonFinite_withDensity_enorm (integrable_im_of_continuousOn hc hS)
  convert h using 3 with x
  rw [Real.eNorm_of_nonneg (hpos x)]

/-- **Poisson representation with continuous boundary values.** If `G` is bounded on the closed
upper half-plane, holomorphic on the open one and continuous on the closed one, with `Im G ≥ 0`
on the real axis, then `Im G(z) = P[Im G(x) dx](z)` on the upper half-plane. -/
theorem im_eq_upperHalfPlanePoissonIntegral_withDensity_of_continuousOn
    (hG : DifferentiableOn ℂ G upperHalfPlaneSet) (hc : ContinuousOn G {z : ℂ | 0 ≤ z.im})
    (hS : ∀ z : ℂ, 0 ≤ z.im → ‖G z‖ ≤ S) (hpos : ∀ x : ℝ, 0 ≤ (G x).im) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) :
    (G z).im =
      upperHalfPlanePoissonIntegral (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (G x).im) z := by
  have hb : upperHalfPlaneBoundaryFun G = fun x : ℝ ↦ G x :=
    funext (upperHalfPlaneBoundaryFun_eq_of_continuousOn hc)
  have hrep := eq_upperHalfPlanePoissonIntegralFun_upperHalfPlaneBoundaryFun hG
    (fun w hw ↦ hS w (le_of_lt hw)) hz
  have hint := integrable_upperHalfPlanePoissonMeasure_upperHalfPlaneBoundaryFun hG
    (fun w hw ↦ hS w (le_of_lt hw))
  rw [hb] at hrep hint
  have hm : AEMeasurable fun x : ℝ ↦ ((G x).im).toNNReal :=
    (continuous_real_toNNReal.comp
      (continuous_im.comp (continuous_comp_ofReal_of_continuousOn hc))).aemeasurable
  rw [hrep, im_upperHalfPlanePoissonIntegralFun hint, upperHalfPlanePoissonIntegral_def]
  simp_rw [ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul₀ hm]
  congr 1
  funext x
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hpos x), mul_comm]

end TauCeti
