/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.VerticalStrip.Disk
import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate
import TauCeti.Analysis.Complex.UpperHalfPlane.Log
import TauCeti.Analysis.Complex.VerticalStrip.Basic
import TauCeti.Analysis.Complex.VerticalStrip.BoundaryLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The holomorphic inverse of the strip-to-disc coordinate

For `0 < θ < 1`, the coordinate `stripToDisk θ` identifies the open vertical strip
`0 < re z < 1` with the open unit disc. Its inverse is the principal logarithm of the
inverse half-plane coordinate, divided by `π i`. This file proves the inverse identities,
holomorphy and the image statements needed to transport bounded holomorphic functions from
the strip to the disc. The centre of the disc is sent to `θ`. A function continuous on the
closed strip pulls back to one continuous from inside the disc at every boundary point other
than the images of the two ends of the strip (`continuousWithinAt_comp_diskToStrip`).

The half-plane coordinate and its inverse are those of
`UpperHalfPlane.discCoordinateHomeomorph`; the logarithm uses its branch with argument in
`(0, π)` on the upper half-plane.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Springer, 1976, §4.3.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Lemma C.2.9.
-/

public section

noncomputable section

open Complex Complex.HadamardThreeLines Filter Metric Set Topology
open scoped ComplexConjugate Real

namespace TauCeti.Complex.HadamardThreeLines

/-- The inverse of `stripToDisk θ` on the open unit disc, for `0 < θ < 1`. -/
def diskToStrip (θ : ℝ) (w : ℂ) : ℂ :=
  log ((exp (π * I * θ) - conj (exp (π * I * θ)) * w) / (1 - w)) / (π * I)

/-- The explicit logarithmic formula for the inverse coordinate. -/
theorem diskToStrip_def (θ : ℝ) (w : ℂ) :
    diskToStrip θ w =
      log ((exp (π * I * θ) - conj (exp (π * I * θ)) * w) / (1 - w)) / (π * I) := (rfl)

variable {θ : ℝ} {w z : ℂ}

private theorem diskToStrip_logArgument_im_pos (hθ : θ ∈ Ioo 0 1)
    (hw : w ∈ ball (0 : ℂ) 1) :
    0 < ((exp (π * I * θ) - conj (exp (π * I * θ)) * w) / (1 - w)).im := by
  let a : UpperHalfPlane := ⟨exp (π * I * θ),
    exp_pi_mul_I_mul_ofReal_im_pos hθ⟩
  let v : Complex.UnitDisc := .mk w (mem_ball_zero_iff.1 hw)
  simpa only [a, v, UpperHalfPlane.discCoordinateInv_apply, UpperHalfPlane.coe_mk,
    Complex.UnitDisc.coe_mk] using UpperHalfPlane.im_discCoordinateInv_pos a v

/-- The inverse coordinate takes the open unit disc into the open vertical strip. -/
theorem diskToStrip_mem_verticalStrip (hθ : θ ∈ Ioo 0 1) (hw : w ∈ ball (0 : ℂ) 1) :
    diskToStrip θ w ∈ verticalStrip 0 1 := by
  have him := diskToStrip_logArgument_im_pos hθ hw
  have hlog := TauCeti.bijOn_log_upperHalfPlaneSet.mapsTo him
  rw [mem_verticalStrip_iff, diskToStrip_def]
  -- Division by `π i` rotates the logarithm's imaginary part into the real part.
  have hre (u : ℂ) : (u / (π * I)).re = u.im / π := by
    simp [div_mul_eq_div_div, div_I, div_ofReal_im]
  rw [hre]
  exact ⟨div_pos hlog.1 Real.pi_pos, (div_lt_one Real.pi_pos).2 hlog.2⟩

/-- Exponentiation recovers the inverse half-plane coordinate whenever it is nonzero. -/
theorem exp_pi_mul_I_mul_diskToStrip
    (hw : (exp (π * I * θ) - conj (exp (π * I * θ)) * w) / (1 - w) ≠ 0) :
    exp (π * I * diskToStrip θ w) =
      (exp (π * I * θ) - conj (exp (π * I * θ)) * w) / (1 - w) := by
  rw [diskToStrip_def, mul_div_cancel₀ _ (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)
    I_ne_zero), exp_log hw]

/-- The strip-to-disc coordinate is left inverse to the logarithmic coordinate on the disc. -/
@[simp]
theorem stripToDisk_diskToStrip (hθ : θ ∈ Ioo 0 1) (hw : w ∈ ball (0 : ℂ) 1) :
    stripToDisk θ (diskToStrip θ w) = w := by
  let a : UpperHalfPlane := ⟨exp (π * I * θ),
    exp_pi_mul_I_mul_ofReal_im_pos hθ⟩
  let v : Complex.UnitDisc := .mk w (mem_ball_zero_iff.1 hw)
  have him := diskToStrip_logArgument_im_pos hθ hw
  rw [stripToDisk_def, exp_pi_mul_I_mul_diskToStrip (ne_of_apply_ne Complex.im him.ne')]
  simpa only [UpperHalfPlane.discCoordinate_def,
    UpperHalfPlane.coe_discCoordinateHomeomorph_symm_apply, UpperHalfPlane.discCoordinateInv_apply,
    a, v, UpperHalfPlane.coe_mk,
    Complex.UnitDisc.coe_mk] using
    UpperHalfPlane.discCoordinate_discCoordinateHomeomorph_symm a v

/-- The logarithmic coordinate is left inverse to the strip-to-disc coordinate on the closed
strip. -/
@[simp]
theorem diskToStrip_stripToDisk (hθ : θ ∈ Ioo 0 1) (hz : z ∈ verticalClosedStrip 0 1) :
    diskToStrip θ (stripToDisk θ z) = z := by
  rw [diskToStrip_def, div_one_sub_stripToDisk hθ hz]
  have hlog := (TauCeti.invOn_log_sub_div_pi_exp_pi_mul_add 0).1
    (show (I * z).im ∈ Icc 0 1 by simpa only [I_mul_im] using mem_verticalClosedStrip_iff.1 hz)
  simpa only [ofReal_zero, add_zero, sub_zero, ← mul_assoc, div_mul_eq_div_div,
    mul_div_cancel_left₀ z I_ne_zero] using congrArg (fun u : ℂ ↦ u / I) hlog

/-- The centre of the disc is sent to the base point of the strip coordinate. -/
@[simp]
theorem diskToStrip_zero (hθ : θ ∈ Ioo 0 1) : diskToStrip θ 0 = θ := by
  simpa only [stripToDisk_self] using
    diskToStrip_stripToDisk (z := (θ : ℂ)) hθ (by simpa using Ioo_subset_Icc_self hθ)

/-- The inverse coordinate is holomorphic throughout the open unit disc. -/
theorem differentiableOn_diskToStrip (hθ : θ ∈ Ioo 0 1) :
    DifferentiableOn ℂ (diskToStrip θ) (ball (0 : ℂ) 1) := by
  let a : UpperHalfPlane := ⟨exp (π * I * θ),
    exp_pi_mul_I_mul_ofReal_im_pos hθ⟩
  intro w hw
  have him := diskToStrip_logArgument_im_pos hθ hw
  have hd := UpperHalfPlane.analyticOnNhd_discCoordinateInv a
  rw [funext (UpperHalfPlane.discCoordinateInv_apply a)] at hd
  dsimp only [a, UpperHalfPlane.coe_mk] at hd
  rw [funext (diskToStrip_def θ)]
  exact (((hd w hw).differentiableAt.clog
    (mem_slitPlane_iff.2 (.inr him.ne'))).div_const _).differentiableWithinAt

/-- The logarithmic coordinate bijects the open unit disc onto the open vertical strip. -/
theorem bijOn_diskToStrip (hθ : θ ∈ Ioo 0 1) :
    BijOn (diskToStrip θ) (ball (0 : ℂ) 1) (verticalStrip 0 1) := by
  refine InvOn.bijOn ⟨fun w hw ↦ stripToDisk_diskToStrip hθ hw,
    fun z hz ↦ diskToStrip_stripToDisk hθ
      (verticalStrip_subset_verticalClosedStrip 0 1 hz)⟩
    (fun w hw ↦ diskToStrip_mem_verticalStrip hθ hw) ?_
  intro z hz
  let a : UpperHalfPlane := ⟨exp (π * I * θ),
    exp_pi_mul_I_mul_ofReal_im_pos hθ⟩
  let b : UpperHalfPlane := ⟨exp (π * I * z),
    TauCeti.exp_pi_mul_I_mul_im_pos (mem_verticalStrip_iff.1 hz)⟩
  apply mem_ball_zero_iff.2
  simpa only [stripToDisk_def, UpperHalfPlane.discCoordinate_def] using
    UpperHalfPlane.norm_discCoordinate_lt_one a b

/-- The pullback of a function continuous on the closed strip under `diskToStrip θ` is continuous
from inside the unit disc at every point other than `1` and `exp (2 π i θ)`, the images of the
two ends of the strip. The content is at the points of the unit circle; off the closed disc the
statement is vacuous. -/
theorem continuousWithinAt_comp_diskToStrip {X : Type*} [TopologicalSpace X] {f : ℂ → X}
    (hθ : θ ∈ Ioo 0 1) (hf : ContinuousOn f (verticalClosedStrip 0 1)) (hw₁ : w ≠ 1)
    (hw₀ : w ≠ exp (π * I * θ) / conj (exp (π * I * θ))) :
    ContinuousWithinAt (f ∘ diskToStrip θ) (ball 0 1) w := by
  let a : UpperHalfPlane := ⟨exp (π * I * θ), exp_pi_mul_I_mul_ofReal_im_pos hθ⟩
  have ha : (a : ℂ) = exp (π * I * θ) := UpperHalfPlane.coe_mk _ _
  have hcoord : diskToStrip θ = fun v ↦ log (((a : ℂ) - conj (a : ℂ) * v) / (1 - v)) / (π * I) :=
    funext fun v ↦ by rw [ha, diskToStrip_def]
  rw [← ha] at hw₀
  have hlim := a.tendsto_log_discCoordinateHomeomorph_symm_div_pi_mul_I hw₁ hw₀
  rw [← hcoord, ← congrFun hcoord w] at hlim
  -- The boundary value `diskToStrip θ w` is a limit of points of the open strip.
  by_cases hcl : w ∈ closure (ball (0 : ℂ) 1)
  swap
  · exact continuousWithinAt_of_notMem_closure hcl
  have hmem : diskToStrip θ w ∈ verticalClosedStrip 0 1 := by
    have : (𝓝[ball (0 : ℂ) 1] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    exact closure_verticalStrip_subset 0 1
      (mem_closure_of_tendsto (tendsto_nhdsWithin_iff.1 hlim).1 (tendsto_nhdsWithin_iff.1 hlim).2)
  have h := a.continuousWithinAt_comp_log_discCoordinateHomeomorph_symm_div_pi_mul_I
    (f := f) (w := w) ?_ hw₁ hw₀
  · rw [hcoord]
    exact h
  · rw [← congrFun hcoord w]
    exact (hf.continuousWithinAt hmem).mono (verticalStrip_subset_verticalClosedStrip 0 1)

end TauCeti.Complex.HadamardThreeLines
