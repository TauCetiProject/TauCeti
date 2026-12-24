/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic

/-!
# Basic order inequalities for multiplication with zero

This file records elementary order inequalities in types with a zero, multiplication, and
`PosMulStrictMono`, as well as linearly ordered commutative groups with zero. When
multiplication by nonnegative elements is only monotone (`PosMulMono`), as in any linearly
ordered semiring, a nonnegative square root of `1` is still `1`.

## Main results

* `TauCeti.mul_lt_of_lt_of_mul_le`: `a * b < d` from `0 ≤ a`, `0 < d`, `b < c`, and `a * c ≤ d`,
  covering both `a = 0` and `0 < a`.
* `TauCeti.mul_mul_le_of_le_one`: `a * b * c ≤ b` from `0 ≤ a ≤ 1`, `0 ≤ b` and `c ≤ 1`.
* `TauCeti.le_div_mul_of_le`: `c ≤ c / a * b` from `0 ≤ c`, `0 < a`, and `a ≤ b`.
* `TauCeti.eq_one_of_nonneg_of_mul_self_eq_one`: `x = 1` from `0 ≤ x` and `x * x = 1`.
-/

public section

namespace TauCeti

/-- Multiplying `b ≥ 0` on both sides by factors at most `1`, the left one nonnegative, does not
increase it: `a * b * c ≤ b`. -/
theorem mul_mul_le_of_le_one {α : Type*} [MulZeroOneClass α] [Preorder α] [PosMulMono α]
    [MulPosMono α] {a b c : α} (ha₀ : 0 ≤ a) (hb : 0 ≤ b) (ha : a ≤ 1) (hc : c ≤ 1) :
    a * b * c ≤ b :=
  (mul_le_of_le_one_right (mul_nonneg ha₀ hb) hc).trans (mul_le_of_le_one_left hb ha)

/-- If `0 ≤ a`, `0 < d`, `b < c`, and `a * c ≤ d`, then `a * b < d`, including the case
`a = 0`. -/
theorem mul_lt_of_lt_of_mul_le {α : Type*} [MulZeroClass α] [PartialOrder α] [PosMulStrictMono α]
    {a b c d : α} (ha : 0 ≤ a) (hd : 0 < d) (hbc : b < c) (h : a * c ≤ d) : a * b < d := by
  rcases ha.eq_or_lt with rfl | ha'
  · simpa using hd
  · exact (mul_lt_mul_of_pos_left hbc ha').trans_le h

/-- Rescaling a nonnegative bound across a positive threshold `a ≤ b`: `c ≤ c / a * b`. -/
theorem le_div_mul_of_le {α : Type*} [CommGroupWithZero α] [LinearOrder α]
    [PosMulMono α] [PosMulReflectLT α] {a b c : α}
    (hc : 0 ≤ c) (ha : 0 < a) (hab : a ≤ b) : c ≤ c / a * b :=
  (div_mul_cancel₀ c ha.ne').symm.trans_le (mul_le_mul_of_nonneg_left hab (div_nonneg hc ha.le))

/-- A nonnegative square root of `1` is `1`, whenever multiplication on the left by a nonnegative
element is monotone, as in any linearly ordered semiring. -/
theorem eq_one_of_nonneg_of_mul_self_eq_one {α : Type*} [MulOneClass α] [Zero α] [LinearOrder α]
    [PosMulMono α] {x : α} (hx : 0 ≤ x) (h : x * x = 1) : x = 1 := by
  -- either strict inequality is self-defeating
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt <;>
  · have := mul_le_mul_of_nonneg_left hlt.le hx
    rw [mul_one, h] at this
    exact this.not_gt hlt

end TauCeti
