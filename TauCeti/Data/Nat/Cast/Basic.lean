/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Cast.Basic
public import Mathlib.Data.Nat.Cast.Order.Basic

/-!
# Unary numerals, casting natural remainders and products, and vanishing numerals

In an additive monoid with one, the unary numeral `Nat.unaryCast n` is the cast `(n : R)`.
The remainder identity `n = c * (n / c) + n % c` can be rearranged using subtraction
after casting to a ring, including when `c = 0`. In a semiring without zero divisors, the numeral
`4 = 2 * 2` vanishes exactly when `2` does.

## Main results

* `Nat.unaryCast_eq_cast`: the unary numeral `((0 + 1) + ⋯) + 1` is the cast of `n`.
* `Nat.cast_mod_eq_sub_mul_div`: `((n % c : ℕ) : R) = n - c * (n / c : ℕ)`.
* `Nat.cast_prod_pow_sub_pow`: cast a product of differences of powers using
  `Nat.cast_sub` and a zero factor when the index reaches the leading exponent.
* `TauCeti.four_eq_zero_iff_two_eq_zero`: without zero divisors, `4 = 0` if and only if `2 = 0`.
* `TauCeti.add_natCast_ne_neg_natCast`: an element off `−ℕ` stays off `−ℕ` after adding a
  natural number.
* `TauCeti.ne_neg_natCast_of_two_mul_ne`: if `2 * a ∉ -ℕ`, then `a ∉ -ℕ`.
* `TauCeti.ne_neg_natCast_of_pos`: with `[AddGroupWithOne α]`, `[PartialOrder α]`,
  `[AddLeftMono α]`, and `[ZeroLEOneClass α]`, any positive element avoids `-ℕ`.
-/

public section

namespace Nat

/-- In an additive monoid with one, the unary numeral `((0 + 1) + ⋯) + 1` is the cast of `n`. -/
@[simp]
theorem unaryCast_eq_cast {R : Type*} [AddMonoidWithOne R] (n : ℕ) : (Nat.unaryCast n : R) = n := by
  induction n with
  | zero => simp [Nat.unaryCast]
  | succ n ih => simp [Nat.unaryCast, ih]

/-- A natural remainder cast into a ring is the dividend minus the divisor times the quotient. -/
theorem cast_mod_eq_sub_mul_div {R : Type*} [NonAssocRing R] (n c : ℕ) :
    ((n % c : ℕ) : R) = n - c * (n / c : ℕ) := by
  rw [eq_sub_iff_add_eq, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]

/-- Casting `∏_{i<r} (q ^ d - q ^ i)` into a commutative ring commutes with all subtractions
when `1 ≤ q`, even if `d < r` and individual factors cannot be cast termwise. -/
theorem cast_prod_pow_sub_pow {R : Type*} [CommRing R] {q : ℕ} (hq : 1 ≤ q) (d r : ℕ) :
    ((∏ i : Fin r, (q ^ d - q ^ i.val) : ℕ) : R) =
      ∏ i : Fin r, ((q : R) ^ d - (q : R) ^ i.val) := by
  by_cases h : d < r
  · let i : Fin r := ⟨d, h⟩
    have hNat : ∏ j : Fin r, (q ^ d - q ^ j.val) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (Nat.sub_self _)
    have hRing : ∏ j : Fin r, ((q : R) ^ d - (q : R) ^ j.val) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    rw [hNat, hRing, Nat.cast_zero]
  · rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_sub (Nat.pow_le_pow_right hq (i.isLt.le.trans (Nat.le_of_not_gt h))),
      Nat.cast_pow, Nat.cast_pow]

end Nat

namespace TauCeti

/-- In a semiring without zero divisors, such as a field, `4 = 2 * 2` vanishes exactly when `2`
does. -/
@[simp]
theorem four_eq_zero_iff_two_eq_zero {R : Type*} [NonAssocSemiring R] [NoZeroDivisors R] :
    (4 : R) = 0 ↔ (2 : R) = 0 := by
  rw [← two_add_two_eq_four, ← two_mul, mul_self_eq_zero]

/-- In an additive commutative group with one, an element off `−ℕ` stays off `−ℕ` after adding a
natural number. -/
theorem add_natCast_ne_neg_natCast {R : Type*} [AddCommGroupWithOne R] {a : R}
    (ha : ∀ m : ℕ, a ≠ -m) (n m : ℕ) : a + n ≠ -m := fun h =>
  ha (m + n) (by rw [Nat.cast_add, neg_add, ← h, add_neg_cancel_right])

/-- If `2 * a` is not a nonpositive integer, then `a` is not a nonpositive integer. -/
theorem ne_neg_natCast_of_two_mul_ne {α : Type*} [NonAssocRing α] {a : α}
    (ha : ∀ n : ℕ, 2 * a ≠ -(n : α)) (m : ℕ) : a ≠ -(m : α) := fun hm ↦
  ha (2 * m) (by rw [hm, Nat.cast_mul, Nat.cast_ofNat, mul_neg])

/-- When addition on the left is monotone and `0 ≤ 1`, any positive element avoids `-ℕ`. -/
theorem ne_neg_natCast_of_pos {α : Type*} [AddGroupWithOne α] [PartialOrder α]
    [AddLeftMono α] [ZeroLEOneClass α] {a : α} (ha : 0 < a) (m : ℕ) :
    a ≠ -(m : α) := fun hm ↦ by
  have hle : -(m : α) + 0 ≤ -(m : α) + m := by gcongr; exact Nat.cast_nonneg' m
  rw [add_zero, neg_add_cancel] at hle
  exact not_lt_of_ge hle (hm ▸ ha)

end TauCeti
