/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Order.Preorder.Finite
import TauCeti.Algebra.Group.TypeTags.Hom

/-!
# Unary numerals, casting natural remainders and products, and vanishing numerals

In an additive monoid with one, the unary numeral `Nat.unaryCast n` is the cast `(n : R)`.
The remainder identity `n = c * (n / c) + n % c` can be rearranged using subtraction
after casting to a ring, including when `c = 0`. In a semiring without zero divisors, the numeral
`4 = 2 * 2` vanishes exactly when `2` does. If `1 ≠ 0`, infinitely many numerals do not vanish.

## Main results

* `Nat.unaryCast_eq_cast`: the unary numeral `((0 + 1) + ⋯) + 1` is the cast of `n`.
* `Nat.castAddMonoidHom_toMultiplicative_injective`: the natural-number cast is injective
  when read multiplicatively in characteristic zero.
* `Nat.cast_mod_eq_sub_mul_div`: `((n % c : ℕ) : R) = n - c * (n / c : ℕ)`.
* `Nat.cast_prod_pow_sub_pow`: cast a product of differences of powers using
  `Nat.cast_sub` and a zero factor when the index reaches the leading exponent.
* `Nat.cast_pow_sub_one_ne_zero`: in characteristic zero, `(q : R) ^ d - 1 ≠ 0` for `1 < q` and
  `d ≠ 0`.
* `TauCeti.four_eq_zero_iff_two_eq_zero`: without zero divisors, `4 = 0` if and only if `2 = 0`.
* `TauCeti.add_natCast_ne_neg_natCast`: an element off `−ℕ` stays off `−ℕ` after adding a
  natural number.
* `TauCeti.natCast_ne_neg_natCast`: in characteristic zero, a nonzero natural number is off `−ℕ`.
* `NeZero.natCast_one`: the instance that the numeral `1` does not vanish if `1 ≠ 0`.
* `TauCeti.infinite_setOf_natCast_ne_zero`: if `1 ≠ 0`, infinitely many natural numbers have a
  nonzero cast; `TauCeti.infinite_setOf_pos_natCast_ne_zero` is the version for positive ones.
-/

public section

namespace Nat

/-- The natural-number cast into a characteristic-zero type is injective when read
multiplicatively. -/
theorem castAddMonoidHom_toMultiplicative_injective (R : Type*) [AddMonoidWithOne R]
    [CharZero R] : Function.Injective (Nat.castAddMonoidHom R).toMultiplicative := by
  rw [AddMonoidHom.toMultiplicative_injective_iff, Nat.coe_castAddMonoidHom]
  exact Nat.cast_injective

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

/-- In a characteristic-zero ring, `(q : R) ^ d - 1 ≠ 0` whenever `1 < q` and `d ≠ 0`. -/
theorem cast_pow_sub_one_ne_zero {R : Type*} [Ring R] [CharZero R] {q d : ℕ}
    (hq : 1 < q) (hd : d ≠ 0) : (q : R) ^ d - 1 ≠ 0 :=
  sub_ne_zero.mpr <| by
    rw [← Nat.cast_pow, ← Nat.cast_one]
    exact Nat.cast_injective.ne (Nat.one_lt_pow hd hq).ne'

end Nat

/-- If `1 ≠ 0`, the cast of the natural number `1` is not zero. -/
instance NeZero.natCast_one {R : Type*} [AddMonoidWithOne R] [NeZero (1 : R)] :
    NeZero ((1 : ℕ) : R) := ⟨by simp⟩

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

/-- In an additive group with one of characteristic zero, a nonzero natural number is not of the
form `−m` for a natural number `m`. -/
theorem natCast_ne_neg_natCast {R : Type*} [AddGroupWithOne R] [CharZero R] {n : ℕ} (hn : n ≠ 0)
    (m : ℕ) : (n : R) ≠ -m := fun h =>
  hn (Nat.eq_zero_of_add_eq_zero_right
    (Nat.cast_eq_zero.mp (by rw [Nat.cast_add, h, neg_add_cancel] : ((n + m : ℕ) : R) = 0)))


/-- If `1 ≠ 0`, infinitely many natural numbers have a nonzero cast: when `n + 1` is cast to `0`,
`n + 2` is cast to `1`. -/
theorem infinite_setOf_natCast_ne_zero (R : Type*) [AddMonoidWithOne R] [NeZero (1 : R)] :
    {n : ℕ | (n : R) ≠ 0}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
  by_cases h : ((N + 1 : ℕ) : R) = 0
  · refine ⟨N + 1 + 1, ?_, by omega⟩
    rw [Set.mem_ofPred_eq, Nat.cast_add_one, h, zero_add]
    exact one_ne_zero
  · exact ⟨N + 1, h, N.lt_succ_self⟩

/-- If `1 ≠ 0`, infinitely many positive natural numbers have a nonzero cast. -/
theorem infinite_setOf_pos_natCast_ne_zero (R : Type*) [AddMonoidWithOne R] [NeZero (1 : R)] :
    {n : ℕ | 0 < n ∧ (n : R) ≠ 0}.Infinite :=
  (infinite_setOf_natCast_ne_zero R).mono fun n hn ↦
    ⟨Nat.pos_of_ne_zero (by rintro rfl; exact hn Nat.cast_zero), hn⟩

end TauCeti
