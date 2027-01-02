/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement

/-!
# Orders of commuting elements

If `n` is prime to the order of `x`, then `x` is itself a power of `x ^ n`
(`exists_pow_eq_self_of_coprime`), so an element commutes with `x ^ n` exactly when it commutes
with `x`.

The order of a product of two commuting elements divides the product of the orders. So if the two
orders are nonzero in a semiring without zero divisors, then so is the order of the product. For a
field of characteristic `p`, this says that the elements of finite order prime to `p` are closed
under products of commuting elements.

## Main results

* `TauCeti.commute_pow_right_iff_of_coprime`: `Commute g (x ^ n) ↔ Commute g x` when `n` is prime
  to the order of `x`.
* `Commute.natCast_orderOf_mul_ne_zero`, and its additive counterpart: the order of a product of
  commuting elements is nonzero in a semiring without zero divisors if the two orders are.
-/

public section

namespace TauCeti

variable {G : Type*} [Monoid G]

/-- An element commutes with a power `x ^ n` of exponent prime to the order of `x` exactly when it
commutes with `x`. -/
@[to_additive /-- An element commutes with a multiple `n • x` with `n` prime to the order of `x`
exactly when it commutes with `x`. -/]
theorem commute_pow_right_iff_of_coprime {g x : G} {n : ℕ} (hn : n.Coprime (orderOf x)) :
    Commute g (x ^ n) ↔ Commute g x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.pow_right n⟩
  obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime hn
  exact hk ▸ h.pow_right k

/-- If the orders of two commuting elements are nonzero in a semiring without zero divisors, then
so is the order of their product. -/
@[to_additive (dont_translate := A) /-- If the additive orders of two commuting elements are nonzero
in a semiring without zero divisors, then so is the additive order of their sum. -/]
theorem _root_.Commute.natCast_orderOf_mul_ne_zero {A : Type*} [Semiring A] [NoZeroDivisors A]
    {x y : G} (h : Commute x y) (hx : (orderOf x : A) ≠ 0) (hy : (orderOf y : A) ≠ 0) :
    (orderOf (x * y) : A) ≠ 0 :=
  ne_zero_of_dvd_ne_zero (mul_ne_zero hx hy)
    ((Nat.cast_dvd_cast h.orderOf_mul_dvd_mul_orderOf).trans (Nat.cast_mul _ _).dvd)

end TauCeti
