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

/-- A positive vertical translate of a Hardy function is the Poisson integral of its
boundary slice. -/
theorem MemUpperHalfPlaneHardy.eq_upperHalfPlanePoissonIntegralFun_slice
    (hF : MemUpperHalfPlaneHardy (ENNReal.ofReal p) F) (hp : 1 ≤ p)
    {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    F (z + s * I) = upperHalfPlanePoissonIntegralFun (fun x : ℝ ↦ F (x + s * I)) z := by
  let G (w : ℂ) := F (w + s * I)
  have hshift (w : ℂ) : (w + s * I).im = w.im + s := by
    rw [add_im, mul_I_im, ofReal_re]
  have hd : DifferentiableOn ℂ G {w | 0 ≤ w.im} := by
    refine hF.differentiableOn.comp (differentiableOn_id.add_const _) fun w hw ↦ ?_
    -- Membership in the upper half-plane means positivity of the imaginary part.
    change 0 < (w + s * I).im
    rw [hshift]
    exact add_pos_of_nonneg_of_pos hw hs
  let C := 2 * (upperHalfPlaneHardyNorm (ENNReal.ofReal p) F).toReal ^ p
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hnorm : ∀ w ∈ upperHalfPlaneSet, ‖G w‖ ≤ (C / (π * s)) ^ p⁻¹ := by
    intro w hw
    have hw' : 0 < w.im := hw
    have hs' : s ≤ (w + s * I).im := by rw [hshift]; exact le_add_of_nonneg_left hw'.le
    have hb := hF.rpow_norm_le hp (hs.trans_le hs')
    have hr := hb.trans (div_le_div_of_nonneg_left hC (mul_pos Real.pi_pos hs)
      (mul_le_mul_of_nonneg_left hs' Real.pi_pos.le))
    calc
      ‖G w‖ = (‖G w‖ ^ p) ^ p⁻¹ := (Real.rpow_rpow_inv (norm_nonneg _) hp0.ne').symm
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hr (inv_nonneg.mpr hp0.le)
  have hbd : upperHalfPlaneBoundaryFun G = fun x : ℝ ↦ F (x + s * I) :=
    funext (upperHalfPlaneBoundaryFun_eq_of_continuousOn hd.continuousOn)
  have hG := eq_upperHalfPlanePoissonIntegralFun_upperHalfPlaneBoundaryFun
    (hd.mono (fun w hw ↦ (show 0 < w.im from hw).le)) hnorm hz
  rwa [hbd] at hG

/-- For a half-plane Hardy function, horizontal `L^p) norms are nonincreasing in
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
  have hslice : Continuous (fun x : ℝ ↦ F (x + s * I)) := by
    apply hF.differentiableOn.continuousOn.comp_continuous (by fun_prop)
    intro x
    -- Every point of the line at height `s` lies in the upper half-plane.
    change 0 < ((x : ℂ) + s * I).im
    simpa only [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add] using (mem_Ioi.mp hs)
  have heq : (fun x : ℝ ↦ F (x + t * I)) = fun x : ℝ ↦
      upperHalfPlanePoissonIntegralFun (fun u : ℝ ↦ F (u + s * I)) (x + u * I) := by
    funext x
    have h := hF.eq_upperHalfPlanePoissonIntegralFun_slice hp hs
      (z := x + u * I) (by
        -- This line lies at positive height `t - s`.
        change 0 < ((x : ℂ) + ↑u * I).im
        simpa only [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add] using hu)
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
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    rw [upperHalfPlaneHardyNorm_def, lt_iSup_iff] at ha
    obtain ⟨s, hs⟩ := ha
    obtain ⟨hs0, hsa⟩ := lt_iSup_iff.mp hs
    filter_upwards [Ioo_mem_nhdsGT hs0] with y hy
    exact hsa.trans_le (hF.antitoneOn_eLpNorm_slice hp hy.1 hs0 hy.2.le)
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (eLpNorm_le_upperHalfPlaneHardyNorm (ENNReal.ofReal p) hy).trans_lt hb

end TauCeti
