/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The grim reaper as a translating graph

For a planar graph of height `u`, the signed curvature with respect to the upward normal
is the derivative of the normalized slope `u' / √(1 + u'²)`. The normal speed is the
time derivative of the height multiplied by the vertical component of that normal.
On the strip `|x| < π / 2` both quantities are `cos x` for the grim reaper.
The computations apply on every strip where cosine is positive.
-/

public section

open Real Filter Topology

namespace TauCeti

/-- Height of the grim reaper at time `t`, intended for `|x| < π / 2`. -/
noncomputable def grimReaper (t x : ℝ) : ℝ := t - log (cos x)

/-- The upward unit normal to the grim reaper in graph coordinates. -/
theorem grimReaper_unitNormal (t : ℝ) {x : ℝ} (hx : 0 < cos x) :
    (-deriv (grimReaper t) x / √(1 + deriv (grimReaper t) x ^ 2),
      (√(1 + deriv (grimReaper t) x ^ 2))⁻¹) = (-sin x, cos x) := by
  have hs : deriv (grimReaper t) x = tan x := by
    unfold grimReaper
    rw [deriv_const_sub, deriv_log_cos hx.ne', neg_neg]
  rw [hs, neg_div, tan_div_sqrt_one_add_tan_sq hx, inv_sqrt_one_add_tan_sq hx]

/-- Normal speed and signed curvature both equal `cos x`, giving the graphical
curve-shortening equation in divergence form. -/
theorem grimReaper_normalSpeed_and_curvature (t : ℝ) {x : ℝ} (hx : 0 < cos x) :
    deriv (fun s ↦ grimReaper s x) t / √(1 + deriv (grimReaper t) x ^ 2) = cos x ∧
      HasDerivAt (fun y ↦ deriv (grimReaper t) y / √(1 + deriv (grimReaper t) y ^ 2))
        (cos x) x := by
  constructor
  · have ht : HasDerivAt (fun s ↦ grimReaper s x) 1 t :=
      (hasDerivAt_id' t).sub_const _
    rw [ht.deriv, one_div]
    exact congrArg Prod.snd (grimReaper_unitNormal t hx)
  · apply (hasDerivAt_sin x).congr_of_eventuallyEq
    filter_upwards [continuous_cos.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    simpa only [neg_div, neg_inj] using congrArg Prod.fst (grimReaper_unitNormal t hy)

end TauCeti
