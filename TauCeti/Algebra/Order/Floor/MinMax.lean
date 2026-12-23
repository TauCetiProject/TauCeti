/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Group.MinMax

/-!
# Floors of minima

In an ordered ring with a floor, the integer part of `-min a (n + b)`, for an integer `n`, is a
maximum of integer parts. If `a` and `b` are the minima of a function on two consecutive intervals,
the second measured from a starting value `n`, then `min a (n + b)` is the minimum on their union.

## Main results

* `Int.floor_neg_min_intCast_add`: `⌊-min a (n + b)⌋ = max ⌊-a⌋ (⌊-b⌋ - n)`.
-/

public section

namespace Int

variable {R : Type*} [Ring R] [LinearOrder R] [IsOrderedAddMonoid R] [FloorRing R]

/-- The integer part of `-min a (n + b)`, for an integer `n`. -/
theorem floor_neg_min_intCast_add (a b : R) (n : ℤ) :
    ⌊-min a (n + b)⌋ = max ⌊-a⌋ (⌊-b⌋ - n) := by
  rw [← max_neg_neg, floor_mono.map_max, neg_add_rev, ← sub_eq_add_neg, floor_sub_intCast]

end Int
