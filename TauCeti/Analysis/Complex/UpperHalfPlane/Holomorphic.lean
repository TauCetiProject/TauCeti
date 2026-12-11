/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Holomorphy in the upper half-plane under moving infinity to a real point

For real `c` the Möbius map `z ↦ c - z⁻¹` is a holomorphic self-map of the open upper half-plane,
which exchanges `0` with infinity and infinity with `c`. Precomposing a function holomorphic in the
upper half-plane with it therefore gives a function holomorphic there, whatever value is assigned
at `0`. This is the holomorphic counterpart of the continuity, limit, image and injectivity facts
about moving infinity to a real point in `TauCeti.Analysis.Complex.UpperHalfPlane.Topology`.

Similarly, the inversion `w ↦ -w⁻¹` carries smoothness of a map `u` on the closed upper half-plane
outside a disc to smoothness of `w ↦ u (-w⁻¹)` on a punctured half-disc about `0`.

## Main results

* `TauCeti.differentiableOn_update_comp_const_sub_inv` -- holomorphy is kept when moving infinity
  to a real point.
* `ContDiffOn.comp_neg_inv_inter_ball_diff_singleton`,
  `DifferentiableOn.differentiableWithinAt_setOf_im_nonneg_neg_inv`: smoothness of `u` on the
  half-plane outside a disc carries over to `w ↦ u (-w⁻¹)` on the punctured half-disc.
-/

public section

open Function Metric Set UpperHalfPlane

namespace TauCeti

/-- **Moving infinity to a real point, holomorphy.** Precomposing a function `g` holomorphic in
the upper half-plane with the Möbius map `z ↦ c - z⁻¹`, whatever its value at `0`, gives a function
holomorphic in the upper half-plane. -/
theorem differentiableOn_update_comp_const_sub_inv {g : ℂ → ℂ}
    (hgd : DifferentiableOn ℂ g upperHalfPlaneSet) (c : ℝ) (L : ℂ) :
    DifferentiableOn ℂ (update (fun z : ℂ => g ((c : ℂ) - z⁻¹)) 0 L) upperHalfPlaneSet := by
  have hH0 : ∀ z ∈ upperHalfPlaneSet, z ≠ 0 := fun z (hz : 0 < z.im) h => by simp [h] at hz
  exact (hgd.comp ((differentiableOn_const _).sub (differentiableOn_id.inv hH0))
    (bijOn_const_sub_inv_upperHalfPlaneSet c).mapsTo).congr fun z hz => update_of_ne (hH0 z hz) _ _

/-- If `u` is `C^n` on the part `{0 ≤ im z} ∩ {‖z‖ > R}` of the closed upper half-plane outside the
disc of radius `R`, then `w ↦ u (-w⁻¹)` is `C^n` on the punctured half-disc
`{0 ≤ im w} ∩ B(0, R⁻¹) \ {0}`. -/
theorem _root_.ContDiffOn.comp_neg_inv_inter_ball_diff_singleton {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℂ → E} {R : ℝ} {n : WithTop ℕ∞}
    (hu : ContDiffOn ℝ n u ({z | 0 ≤ z.im} ∩ (closedBall 0 R)ᶜ)) :
    ContDiffOn ℝ n (fun w ↦ u (-w⁻¹)) ({z | 0 ≤ z.im} ∩ (ball 0 R⁻¹ \ {0})) :=
  hu.comp ((contDiffOn_inv ℝ).neg.mono fun w (hw : w ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball 0 R⁻¹ \ {0})) ↦
    hw.2.2) (mapsTo_neg_inv_inter_ball_diff_singleton R)

/-- If `u` is differentiable on the part `{0 ≤ im z} ∩ {‖z‖ > R}` of the closed upper half-plane
outside the disc of radius `R`, then it is differentiable within the closed upper half-plane at
`-w⁻¹` for every `w` in the punctured half-disc `{0 ≤ im w} ∩ B(0, R⁻¹) \ {0}`. -/
theorem _root_.DifferentiableOn.differentiableWithinAt_setOf_im_nonneg_neg_inv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℂ → E} {R : ℝ}
    (hu : DifferentiableOn ℝ u ({z | 0 ≤ z.im} ∩ (closedBall 0 R)ᶜ)) {w : ℂ}
    (hw : w ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball 0 R⁻¹ \ {0})) :
    DifferentiableWithinAt ℝ u {z | 0 ≤ z.im} (-w⁻¹) :=
  have hw' := mapsTo_neg_inv_inter_ball_diff_singleton R hw
  (differentiableWithinAt_inter (isClosed_closedBall.isOpen_compl.mem_nhds hw'.2)).1 (hu _ hw')

end TauCeti
