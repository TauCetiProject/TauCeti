/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Boundary.Function
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Function
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Bounded holomorphic functions continuous up to the boundary

Let `G` be bounded on the closed upper half-plane, holomorphic on the open one and continuous on
the closed one, with `Im G ≥ 0` on the real axis. Then `Im G` is the Poisson integral of the
measure `Im G(x) dx`. This identifies the measure of the Poisson representation of `Im G` when the
boundary values are attained continuously.

## Main results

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
  have hm : AEMeasurable fun x : ℝ ↦ (G x).im :=
    (continuous_im.comp (continuous_comp_ofReal_of_continuousOn hc)).aemeasurable
  rw [hrep, im_upperHalfPlanePoissonIntegralFun hint, upperHalfPlanePoissonIntegral_def,
    TauCeti.MeasureTheory.integral_withDensity_ofReal hm (.of_forall hpos)]
  simp_rw [smul_eq_mul, mul_comm]

end TauCeti
