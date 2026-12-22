/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Sub.Defs
import Mathlib.Algebra.Order.Sub.Basic

/-!
# The natural floor and truncated subtraction

A nonnegative element `a` of a floor semiring with ordered subtraction, such as `ℝ≥0`, is the sum of
its natural floor and the difference `a - ⌊a⌋₊`, which is at most one. For ordered rings, Mathlib
has `Nat.self_sub_floor_lt_one`.

## Main results

* `Nat.floor_add_self_tsub_floor`: `⌊a⌋₊ + (a - ⌊a⌋₊) = a` for `0 ≤ a`.
* `Nat.self_tsub_floor_le_one`: `a - ⌊a⌋₊ ≤ 1`.
-/

public section

namespace Nat

variable {R : Type*} [Semiring R] [LinearOrder R] [FloorSemiring R] [Sub R] [OrderedSub R]

/-- A nonnegative element is the sum of its natural floor and the remaining part. -/
theorem floor_add_self_tsub_floor [ExistsAddOfLE R] [IsStrictOrderedRing R] {a : R} (ha : 0 ≤ a) :
    (⌊a⌋₊ : R) + (a - ⌊a⌋₊) = a :=
  add_tsub_cancel_of_le (floor_le ha)

/-- The difference of an element and its natural floor is at most one. -/
theorem self_tsub_floor_le_one [IsStrictOrderedRing R] (a : R) : a - ⌊a⌋₊ ≤ 1 :=
  tsub_le_iff_left.2 (lt_floor_add_one a).le

end Nat
