/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.CharP.Reduced

/-!
# Multiplicative orders in characteristic `p`

A reduced commutative ring of prime characteristic `p` has no nontrivial `p`-th roots of unity,
since the Frobenius endomorphism is injective. So every element of finite multiplicative order has
order prime to `p` (`IsOfFinOrder.coprime_orderOf_of_charP`); in a finite field this applies to
every nonzero element.
-/

public section

/-- In a reduced commutative ring of prime characteristic `p`, an element of finite multiplicative
order has order prime to `p`. -/
theorem IsOfFinOrder.coprime_orderOf_of_charP {R : Type*} [CommRing R] [IsReduced R] {p : ℕ}
    (hp : p.Prime) [CharP R p] {x : R} (hx : IsOfFinOrder x) : (orderOf x).Coprime p := by
  have := Fact.mk hp
  refine ((Nat.Prime.coprime_iff_not_dvd hp).2 ?_).symm
  rintro ⟨j, hj⟩
  have hpos := hx.orderOf_pos
  have hj0 : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hxj : x ^ j = 1 := by
    rw [← ExpChar.pow_prime_pow_mul_eq_one_iff p 1 j x, pow_one, ← hj, pow_orderOf_eq_one]
  have hle := Nat.le_of_dvd hj0 (orderOf_dvd_of_pow_eq_one hxj)
  have h2 := Nat.mul_le_mul_right j hp.two_le
  omega
