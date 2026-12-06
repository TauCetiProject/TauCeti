/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.Linarith

/-!
# Monotonicity of convex and concave functions of one variable

Cutting off a convex function of one variable from below at a level `d` above its value at a point
`c ∈ s` produces a nondecreasing function on `s ∩ Ici c`: for `c ≤ a ≤ b` with `b ∈ s`, convexity
on the segment `[c, b]` bounds `Φ a ≤ max (Φ c) (Φ b) ≤ max (Φ b) d` via `ConvexOn.le_on_segment`.

A concave function that is bounded below on a set unbounded above is nondecreasing there: a
decrease between two points would continue with at least the same negative slope to the right,
and the function would eventually fall below any bound. In particular a nonnegative function
concave on `[0, ∞)` is nondecreasing on `[0, ∞)`.

## Main results

* `ConvexOn.monotoneOn_max_const`: if `Φ` is convex on `s` and `c ∈ s` with `Φ c ≤ d`, then
  `x ↦ max (Φ x) d` is nondecreasing on `s ∩ Ici c`.
* `ConcaveOn.monotoneOn_of_bddBelow`: a function concave on a set `s` that is not bounded above,
  and bounded below on `s`, is nondecreasing on `s`.
-/

public section

open Set

namespace ConvexOn

/-- Truncating a function convex on `s` from below at any level `d ≥ Φ c` (with `c ∈ s`) produces
a nondecreasing function on `s ∩ Ici c`. -/
theorem monotoneOn_max_const {𝕜 β : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β] [Module 𝕜 β] [PosSMulStrictMono 𝕜 β]
    {Φ : 𝕜 → β} {s : Set 𝕜} {c : 𝕜} {d : β} (hΦ : ConvexOn 𝕜 s Φ) (hc : c ∈ s) (hd : Φ c ≤ d) :
    MonotoneOn (fun x ↦ max (Φ x) d) (s ∩ Ici c) := by
  intro a ha b hb hab
  exact max_le
    ((hΦ.le_on_segment hc hb.1 (Icc_subset_segment ⟨ha.2, hab⟩)).trans
      (max_le (hd.trans (le_max_right _ _)) (le_max_left _ _)))
    (le_max_right _ _)

end ConvexOn

namespace ConcaveOn

/-- A function concave on a set `s` that is not bounded above, and whose values on `s` are bounded
below, is nondecreasing on `s`. -/
theorem monotoneOn_of_bddBelow {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {f : 𝕜 → 𝕜} {s : Set 𝕜} (hf : ConcaveOn 𝕜 s f) (hs : ¬BddAbove s)
    (hb : BddBelow (f '' s)) : MonotoneOn f s := by
  obtain ⟨c, hc⟩ := hb
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  by_contra! hlt
  -- The slope `m` of `f` on `[x, y]` is negative, and concavity keeps the slopes to the right of
  -- `y` at most `m`; at a point `z ∈ s` past `y + (f y - c + 1) / (-m)` the value drops below `c`.
  set m := (f y - f x) / (y - x)
  have hm : m < 0 := div_neg_of_neg_of_pos (sub_neg.2 hlt) (sub_pos.2 hxy)
  have hcy : c ≤ f y := hc ⟨y, hy, rfl⟩
  obtain ⟨z, hz, hzlt⟩ := not_bddAbove_iff.1 hs (y + (f y - c + 1) / -m)
  have hyz : y < z :=
    (le_add_of_nonneg_right (div_nonneg (by linarith) (neg_nonneg.2 hm.le))).trans_lt hzlt
  have hslope := hf.slope_anti_adjacent hx hz hxy hyz
  rw [div_le_iff₀ (sub_pos.2 hyz)] at hslope
  have hbound : m * (z - y) < -(f y - c + 1) := by
    have := (div_lt_iff₀ (neg_pos.2 hm)).1 (lt_sub_iff_add_lt'.2 hzlt)
    linarith
  have hcz : c ≤ f z := hc ⟨z, hz, rfl⟩
  linarith

end ConcaveOn
