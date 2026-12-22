/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Function
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Boundary.Function
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Contraction
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Topology.Order.Monotone

/-!
# Poisson representation of Hardy slices

A positive vertical translate of a half-plane Hardy function is bounded and continuous up to
the real line. It is the Poisson integral of the corresponding horizontal slice. The Poisson
contraction then proves that the slice norms are nonincreasing in height.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Topology
open scoped Real ENNReal
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

variable {F : ℂ → ℂ} {p : ℝ}

/-- A positive vertical translate of a Hardy function is holomorphic on the closed upper
half-plane. -/
theorem MemUpperHalfPlaneHardy.differentiableOn_add_mul_I {p : ℝ≥0∞}
    (hF : MemUpperHalfPlaneHardy p F) {s : ℝ} (hs : 0 < s) :
    DifferentiableOn ℂ (fun w ↦ F (w + s * I)) {w | 0 ≤ w.im} :=
  hF.differentiableOn.comp (differentiableOn_id.add_const _) fun w (hw : 0 ≤ w.im) ↦ by
    simpa [upperHalfPlaneSet] using add_pos_of_nonneg_of_pos hw hs

/-- A positive vertical translate of a Hardy function is bounded on the upper half-plane:
`|F(w + is)| ≤ (2 ‖F‖_p^p / (π s))^{1/p}` for `0 < p < ∞`. -/
theorem MemUpperHalfPlaneHardy.norm_add_mul_I_le {p : ℝ≥0∞} (hF : MemUpperHalfPlaneHardy p F)
    (hp : 0 < p) (hp_top : p ≠ ∞) {s : ℝ} (hs : 0 < s) {w : ℂ} (hw : w ∈ upperHalfPlaneSet) :
    ‖F (w + s * I)‖ ≤
      (2 * (upperHalfPlaneHardyNorm p F).toReal ^ p.toReal / (π * s)) ^ p.toReal⁻¹ := by
  have hw' : 0 < w.im := hw
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
  have him : (w + s * I).im = w.im + s := by simp
  have hb := MemUpperHalfPlaneHardy.rpow_norm_le (p := p.toReal) hr
    (by rwa [ENNReal.ofReal_toReal hp_top]) (z := w + s * I) (by rw [him]; positivity)
  rw [ENNReal.ofReal_toReal hp_top, him] at hb
  rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hr,
    Real.rpow_inv_rpow (by positivity) hr.ne']
  refine hb.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
  gcongr
  exact le_add_of_nonneg_left hw'.le

/-- A positive vertical translate of a Hardy function is the Poisson integral of its
boundary slice. -/
theorem MemUpperHalfPlaneHardy.eq_upperHalfPlanePoissonIntegralFun_slice
    (hF : MemUpperHalfPlaneHardy (ENNReal.ofReal p) F) (hp : 0 < p)
    {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    F (z + s * I) = upperHalfPlanePoissonIntegralFun (fun x : ℝ ↦ F (x + s * I)) z := by
  have hd := hF.differentiableOn_add_mul_I hs
  have hG := eq_upperHalfPlanePoissonIntegralFun_upperHalfPlaneBoundaryFun
    (hd.mono fun w (hw : 0 < w.im) ↦ hw.le)
    (fun w hw ↦ hF.norm_add_mul_I_le (ENNReal.ofReal_pos.2 hp) ENNReal.ofReal_ne_top hs hw) hz
  rwa [funext (upperHalfPlaneBoundaryFun_eq_of_continuousOn hd.continuousOn)] at hG

/-- For a half-plane Hardy function, horizontal `L^p` norms are nonincreasing in
the positive height. -/
theorem MemUpperHalfPlaneHardy.antitoneOn_eLpNorm_slice
    (hF : MemUpperHalfPlaneHardy (ENNReal.ofReal p) F) (hp : 1 ≤ p) :
    AntitoneOn (fun y : ℝ ↦ eLpNorm (fun x : ℝ ↦ F (x + y * I)) (ENNReal.ofReal p) volume)
      (Ioi 0) := by
  intro s hs t _ hst
  obtain rfl | hst := hst.eq_or_lt
  · exact le_rfl
  let u : ℝ := t - s
  have hu : 0 < u := sub_pos.mpr hst
  have hslice := hF.continuous_slice (mem_Ioi.mp hs)
  have heq : (fun x : ℝ ↦ F (x + t * I)) = fun x : ℝ ↦
      upperHalfPlanePoissonIntegralFun (fun u : ℝ ↦ F (u + s * I)) (x + u * I) := by
    funext x
    have h := hF.eq_upperHalfPlanePoissonIntegralFun_slice (zero_lt_one.trans_le hp) hs
      (z := x + u * I) (add_mul_I_mem_upperHalfPlaneSet x hu)
    have hus : u + s = t := sub_add_cancel _ _
    have he : (x : ℂ) + ↑u * I + s * I = x + t * I := by
      rw [add_assoc, ← add_mul, ← ofReal_add, hus]
    rw [he] at h
    exact h
  -- Expand the two applications of the slice norm.
  change eLpNorm (fun x : ℝ ↦ F (x + t * I)) (ENNReal.ofReal p) volume ≤ _
  rw [heq]
  exact eLpNorm_upperHalfPlanePoissonIntegralFun_add_mul_I_le hslice.aestronglyMeasurable
    (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp) hu

/-- The Hardy norm is the limit of the slice norms as the height decreases to zero. -/
theorem MemUpperHalfPlaneHardy.tendsto_eLpNorm_slice_nhdsGT_zero
    (hF : MemUpperHalfPlaneHardy (ENNReal.ofReal p) F) (hp : 1 ≤ p) :
    Tendsto (fun y : ℝ ↦ eLpNorm (fun x : ℝ ↦ F (x + y * I)) (ENNReal.ofReal p) volume)
      (𝓝[>] 0) (𝓝 (upperHalfPlaneHardyNorm (ENNReal.ofReal p) F)) := by
  simpa only [sSup_image, mem_Ioi, upperHalfPlaneHardyNorm_def] using
    (hF.antitoneOn_eLpNorm_slice hp).tendsto_nhdsGT (OrderTop.bddAbove _)

end TauCeti
