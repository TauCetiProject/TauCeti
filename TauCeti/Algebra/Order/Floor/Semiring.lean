/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Sub.Defs
public import Mathlib.Order.Interval.Finset.Nat

/-!
# The natural floor, the natural ceiling and truncated subtraction

A nonnegative element `a` of a floor semiring with ordered subtraction, such as `ℝ≥0`, is the sum of
its natural floor and the difference `a - ⌊a⌋₊`, which is less than one. For ordered rings,
Mathlib has `Nat.self_sub_floor_lt_one`. Away from the positive integers, the natural floor of `a`
is `⌈a⌉₊ - 1`.

For `z ≤ y`, the natural numbers strictly between `⌊z⌋₊` and `⌈y⌉₊` number at most `y - z + 1`. This
follows from the bound `⌈y⌉₊ - m < y - z + 1` for natural numbers `m ≥ z`.

## Main results

* `Nat.monotone_floor_const_mul`: `b ↦ ⌊a * b⌋₊` is monotone for `0 ≤ a`.
* `Nat.floor_add_self_tsub_floor`: `⌊a⌋₊ + (a - ⌊a⌋₊) = a` for `0 ≤ a`.
* `Nat.self_tsub_floor_lt_one`: `a - ⌊a⌋₊ < 1`.
* `Nat.ceil_sub_one_eq_floor`: `⌈a⌉₊ - 1 = ⌊a⌋₊` if `a` is not a positive integer.
* `TauCeti.natCast_ceil_sub_lt_sub_add_one`: `⌈y⌉₊ - m < y - z + 1` for `z ≤ y` and `z ≤ m`.
* `TauCeti.card_Ioo_floor_ceil_le`: the natural numbers strictly between `⌊z⌋₊` and `⌈y⌉₊`
  number at most `y - z + 1`, for `z ≤ y`.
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

namespace TauCeti

variable {R : Type*} [Semiring R] [LinearOrder R] [IsOrderedCancelAddMonoid R] [FloorSemiring R]
  [Sub R] [OrderedSub R]

/-- If `z ≤ y` and `z ≤ m` for a natural number `m`, then `⌈y⌉₊ - m` is strictly less than
`y - z + 1`. This holds for both ordinary and truncated subtraction in `R`. -/
theorem natCast_ceil_sub_lt_sub_add_one {y z : R} {m : ℕ} (hzy : z ≤ y) (hzm : z ≤ m) :
    ((⌈y⌉₊ - m : ℕ) : R) < y - z + 1 := by
  rcases le_or_gt ⌈y⌉₊ m with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    exact add_pos_of_nonneg_of_pos (le_tsub_of_add_le_left ((add_zero z).trans_le hzy))
      (by simp)
  · refine lt_of_add_lt_add_right (a := (m : R)) ?_
    calc
      ((⌈y⌉₊ - m : ℕ) : R) + m = ⌈y⌉₊ := by rw [← Nat.cast_add, Nat.sub_add_cancel h.le]
      _ < y + 1 := Nat.ceil_lt_add_one (Nat.ceil_pos.1 (Nat.zero_lt_of_lt h)).le
      _ ≤ y - z + z + 1 := by gcongr; exact le_tsub_add
      _ ≤ y - z + 1 + m := by rw [add_right_comm]; gcongr

/-- For `z ≤ y`, the natural numbers strictly between `⌊z⌋₊` and `⌈y⌉₊` number at most
`y - z + 1`. For `y ≤ 0` there are none. This holds for both ordinary and truncated subtraction. -/
theorem card_Ioo_floor_ceil_le {y z : R} (hzy : z ≤ y) :
    ((Finset.Ioo ⌊z⌋₊ ⌈y⌉₊).card : R) ≤ y - z + 1 := by
  rw [Nat.card_Ioo, Nat.sub_sub]
  exact (natCast_ceil_sub_lt_sub_add_one hzy (by simpa using (Nat.lt_floor_add_one z).le)).le

end TauCeti
