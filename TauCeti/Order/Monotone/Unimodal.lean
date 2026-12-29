/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Lattice

/-!
# A lower bound for unimodal functions

A function that is monotone on `[a, m]` and antitone on `[m, b]` is, on `[a, b]`, at least the
meet of its two end values, which is the smaller one in a linear order.
-/

public section

open Set

/-- If `f` is monotone on `[a, m]` and antitone on `[m, b]`, then `f a ⊓ f b ≤ f r` for every
`r ∈ [a, b]`. The point `m` may lie outside `[a, b]`. -/
theorem MonotoneOn.inf_le_of_antitoneOn {α β : Type*} [LinearOrder α] [SemilatticeInf β]
    {f : α → β} {a m b r : α} (hmono : MonotoneOn f (Icc a m))
    (hanti : AntitoneOn f (Icc m b)) (hr : r ∈ Icc a b) : f a ⊓ f b ≤ f r := by
  rcases le_total r m with hrm | hmr
  · exact inf_le_of_left_le (hmono ⟨le_rfl, hr.1.trans hrm⟩ ⟨hr.1, hrm⟩ hr.1)
  · exact inf_le_of_right_le (hanti ⟨hmr, hr.2⟩ ⟨hmr.trans hr.2, le_rfl⟩ hr.2)
