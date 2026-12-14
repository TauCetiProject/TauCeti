/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# Steps of size at most one into a gap

For `s < r` in a linearly ordered field there is a step `0 < δ ≤ 1` with `s + δ < r`
(`TauCeti.exists_pos_le_one_add_lt`). Inductions that shrink a window of radius `r` by a step at
each order, while using estimates whose constants need the step to be at most one, take their
steps this way.
-/

public section

namespace TauCeti

/-- A step `0 < δ ≤ 1` with `s + δ < r`, for `s < r`. -/
theorem exists_pos_le_one_add_lt {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {s r : α} (hs : s < r) : ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ s + δ < r :=
  ⟨min 1 ((r - s) / 2), lt_min one_pos (by linarith), min_le_left _ _,
    by linarith [min_le_right 1 ((r - s) / 2)]⟩

end TauCeti
