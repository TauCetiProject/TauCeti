/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Sub.Defs

/-!
# The natural floor, the natural ceiling and truncated subtraction

A nonnegative element `a` of a floor semiring with ordered subtraction, such as `ℝ≥0`, is the sum of
its natural floor and the difference `a - ⌊a⌋₊`, which is less than one. For ordered rings,
Mathlib has `Nat.self_sub_floor_lt_one`. Away from the positive integers, the natural floor of `a`
is `⌈a⌉₊ - 1`.

## Main results

* `Nat.monotone_floor_const_mul`: `b ↦ ⌊a * b⌋₊` is monotone for `0 ≤ a`.
* `Nat.floor_add_self_tsub_floor`: `⌊a⌋₊ + (a - ⌊a⌋₊) = a` for `0 ≤ a`.
* `Nat.self_tsub_floor_lt_one`: `a - ⌊a⌋₊ < 1`.
* `Nat.ceil_sub_one_eq_floor`: `⌈a⌉₊ - 1 = ⌊a⌋₊` if `a` is not a positive integer.
-/

public section

namespace Nat

/-- The natural floor of `a * b` is monotone in `b`, for `a ≥ 0`. -/
theorem monotone_floor_const_mul {R : Type*} [Semiring R] [LinearOrder R] [FloorSemiring R]
    [PosMulMono R] {a : R} (ha : 0 ≤ a) : Monotone fun b ↦ ⌊a * b⌋₊ :=
  fun _ _ h ↦ floor_mono (mul_le_mul_of_nonneg_left h ha)

variable {R : Type*} [Semiring R] [LinearOrder R] [FloorSemiring R] [IsOrderedAddMonoid R] [Sub R]
  [OrderedSub R] [ExistsAddOfLE R]

/-- A nonnegative element is the sum of its natural floor and the remaining part. -/
theorem floor_add_self_tsub_floor {a : R} (ha : 0 ≤ a) :
    (⌊a⌋₊ : R) + (a - ⌊a⌋₊) = a :=
  add_tsub_cancel_of_le (floor_le ha)

/-- The difference of an element and its natural floor is less than one. -/
theorem self_tsub_floor_lt_one (a : R) : a - ⌊a⌋₊ < 1 := by
  obtain ha | ha := le_total 0 a
  · refine lt_of_not_ge fun h ↦ (lt_floor_add_one a).not_ge ?_
    calc (⌊a⌋₊ : R) + 1 ≤ ⌊a⌋₊ + (a - ⌊a⌋₊) := by gcongr
      _ = a := floor_add_self_tsub_floor ha
  · simpa [floor_of_nonpos ha] using lt_floor_add_one a

/-- Away from the positive integers, the natural floor is one less than the natural ceiling; at
and below `0` both sides are `0`, by truncated subtraction. -/
theorem ceil_sub_one_eq_floor {R : Type*} [Semiring R] [LinearOrder R] [FloorSemiring R] {a : R}
    (h : ∀ n : ℕ, a ≠ n + 1) : ⌈a⌉₊ - 1 = ⌊a⌋₊ := by
  refine (Nat.sub_le_iff_le_add.2 (ceil_le_floor_add_one a)).antisymm ?_
  rcases hn : ⌊a⌋₊ with _ | n
  · exact Nat.zero_le _
  · have hle : ((n + 1 : ℕ) : R) ≤ a := hn ▸ floor_le (le_of_lt (pos_of_floor_pos (by omega)))
    exact Nat.le_sub_one_of_lt (lt_ceil.2 (hle.lt_of_ne' (by simpa using h n)))

end Nat
