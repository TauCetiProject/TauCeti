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
is `⌈a⌉₊ - 1`. For nonnegative `a` and `b`, the natural floor of `a + b` is `⌊a⌋₊ + ⌊b⌋₊` or
`⌊a⌋₊ + ⌊b⌋₊ + 1`.

For `z ≤ y`, the natural numbers strictly between `⌊z⌋₊` and `⌈y⌉₊` number at most `y - z + 1`. This
follows from the bound `⌈y⌉₊ - m < y - z + 1` for natural numbers `m ≥ z`.

## Main results

* `Nat.monotone_floor_const_mul`: `b ↦ ⌊a * b⌋₊` is monotone for `0 ≤ a`.
* `Nat.floor_add_self_tsub_floor`: `⌊a⌋₊ + (a - ⌊a⌋₊) = a` for `0 ≤ a`.
* `Nat.self_tsub_floor_lt_one`: `a - ⌊a⌋₊ < 1`.
* `Nat.ceil_sub_one_eq_floor`: `⌈a⌉₊ - 1 = ⌊a⌋₊` if `a` is not a positive integer.
* `Nat.le_floor_add`: `⌊a⌋₊ + ⌊b⌋₊ ≤ ⌊a + b⌋₊` for `0 ≤ a` and `0 ≤ b`.
* `Nat.floor_add_le_floor_add_floor_add_one`: `⌊a + b⌋₊ ≤ ⌊a⌋₊ + ⌊b⌋₊ + 1`.
* `Nat.abs_floor_sub_floor_lt`: `|⌊a⌋₊ - ⌊b⌋₊| < |a - b| + 1` in an ordered ring.
* `Nat.image_natCast_Ici_inter_Iic`: the natural numbers from `m` on that are at most `a ≥ 0` are
  the natural numbers from `m` to `⌊a⌋₊`.
* `Set.finite_image_natCast_inter_Iic`: a set of natural numbers has finitely many elements that are
  at most `a`.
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

/-- The natural floors of two elements of an additively ordered ring differ by less than one more
than the elements do, whatever their signs. For integer floors, see
`Int.abs_floor_sub_floor_sub_lt`. -/
theorem abs_floor_sub_floor_lt {R : Type*} [Ring R] [LinearOrder R] [IsOrderedAddMonoid R]
    [FloorSemiring R] (a b : R) : |(⌊a⌋₊ : R) - ⌊b⌋₊| < |a - b| + 1 := by
  have key (a b : R) : (⌊a⌋₊ : R) - ⌊b⌋₊ < |a - b| + 1 := by
    rcases le_total 0 a with ha | ha
    · rw [sub_lt_iff_lt_add, add_assoc, add_comm 1]
      calc (⌊a⌋₊ : R) ≤ a := floor_le ha
        _ = (a - b) + b := (sub_add_cancel a b).symm
        _ < |a - b| + (⌊b⌋₊ + 1) := add_lt_add_of_le_of_lt (le_abs_self _) (lt_floor_add_one b)
    · rw [floor_of_nonpos ha, cast_zero, zero_sub]
      exact (neg_nonpos.2 (FloorSemiring.natCast_nonneg _)).trans_lt
        (add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos)
  refine abs_sub_lt_iff.2 ⟨key a b, ?_⟩
  rw [abs_sub_comm]
  exact key b a

/-- The natural floor is superadditive on nonnegative elements. For integer floors, see
`Int.le_floor_add`. -/
theorem le_floor_add {R : Type*} [Semiring R] [LinearOrder R] [FloorSemiring R]
    [IsOrderedAddMonoid R] {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : ⌊a⌋₊ + ⌊b⌋₊ ≤ ⌊a + b⌋₊ :=
  le_floor <| by
    rw [cast_add]
    exact _root_.add_le_add (floor_le ha) (floor_le hb)

/-- The natural floor of a sum exceeds the sum of the natural floors by at most one. For integer
floors, see `Int.le_floor_add_floor`. -/
theorem floor_add_le_floor_add_floor_add_one {R : Type*} [Semiring R] [LinearOrder R]
    [FloorSemiring R] [IsOrderedCancelAddMonoid R] (a b : R) : ⌊a + b⌋₊ ≤ ⌊a⌋₊ + ⌊b⌋₊ + 1 := by
  refine le_of_lt_succ ((floor_lt' (succ_ne_zero _)).2 ?_)
  calc a + b < ⌊a⌋₊ + 1 + (⌊b⌋₊ + 1) :=
        _root_.add_lt_add (lt_floor_add_one a) (lt_floor_add_one b)
    _ = (⌊a⌋₊ + ⌊b⌋₊ + 1 : ℕ).succ := by
        push_cast
        rw [add_add_add_comm, ← add_assoc]

/-- The natural numbers `n ≥ m` with `n ≤ a` are the natural numbers from `m` to `⌊a⌋₊`, for
`a ≥ 0`. -/
theorem image_natCast_Ici_inter_Iic {R : Type*} [Semiring R] [PartialOrder R] [FloorSemiring R]
    (m : ℕ) {a : R} (ha : 0 ≤ a) :
    (Nat.cast '' Set.Ici m : Set R) ∩ Set.Iic a = Nat.cast '' Set.Icc m ⌊a⌋₊ := by
  rw [← Set.image_inter_preimage, ← Set.Ici_inter_Iic]
  congr 2
  ext n
  exact (le_floor_iff ha).symm

end Nat

/-- A set of natural numbers has finitely many elements that are at most `a`, for each element `a`
of a floor semiring. -/
theorem Set.finite_image_natCast_inter_Iic {R : Type*} [Semiring R] [PartialOrder R]
    [FloorSemiring R] (s : Set ℕ) (a : R) : ((Nat.cast '' s : Set R) ∩ Iic a).Finite := by
  rw [← image_inter_preimage]
  exact ((finite_Iic ⌊a⌋₊).subset fun n (hn : n ∈ s ∩ _) ↦ Nat.le_floor hn.2).image _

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
