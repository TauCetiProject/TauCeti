/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Tendsto

/-!
# Functions tending to infinity eventually exceed bounded sets

A function `f` that tends to `atTop` along a filter `l` eventually exceeds every element of a set
bounded above (`Filter.Tendsto.eventually_forall_lt_of_bddAbove`), and dually a function tending to
`atBot` eventually lies below every element of a set bounded below. This is the uniform version of
Mathlib's `Filter.Tendsto.eventually_gt_atTop` over a bounded set of thresholds.

Conversely, a function that is monotone on a set belonging to `atTop`, such as a half-line, and
unbounded above there tends to `atTop` (`MonotoneOn.tendsto_atTop_atTop_of_not_bddAbove`). This is
the `MonotoneOn` form of Mathlib's `Filter.tendsto_atTop_atTop_of_monotone'`.
-/

public section

namespace Filter

variable {α β : Type*} [Preorder β]

/-- If `f` tends to `atTop` along `l`, then eventually along `l` the value of `f` exceeds every
element of a set `s` bounded above. -/
@[to_dual eventually_forall_gt_of_bddBelow /-- If `f` tends to `atBot` along `l`, then eventually
along `l` the value of `f` lies below every element of a set `s` bounded below. -/]
theorem Tendsto.eventually_forall_lt_of_bddAbove [NoTopOrder β] {f : α → β} {l : Filter α}
    (hf : Tendsto f l atTop) {s : Set β} (hs : BddAbove s) : ∀ᶠ x in l, ∀ y ∈ s, y < f x := by
  obtain ⟨b, hb⟩ := hs
  filter_upwards [hf.eventually_gt_atTop b] with x hx y hy
  exact (hb hy).trans_lt hx

end Filter

open Filter in
/-- If `f` is monotone on a set `s` belonging to `atTop`, and the values of `f` on `s` are not
bounded above, then `f` tends to `atTop` along `atTop`. -/
@[to_dual /-- If `f` is monotone on a set `s` belonging to
`atBot`, and the values of `f` on `s` are not bounded below, then `f` tends to `atBot` along
`atBot`. -/]
theorem MonotoneOn.tendsto_atTop_atTop_of_not_bddAbove {α β : Type*} [Preorder α] [LinearOrder β]
    {f : α → β} {s : Set α} (hf : MonotoneOn f s) (hs : s ∈ atTop) (h : ¬BddAbove (f '' s)) :
    Tendsto f atTop atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  obtain ⟨_, ⟨x, hx, rfl⟩, hb⟩ := not_bddAbove_iff.1 h b
  filter_upwards [hs, eventually_ge_atTop x] with y hy hxy
  exact hb.le.trans (hf hx hy hxy)
