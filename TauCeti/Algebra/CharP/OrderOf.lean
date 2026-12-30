/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# Multiplicative orders in characteristic `p`

A reduced ring of prime characteristic `p`, commutative or not, has no nontrivial `p`-th roots of
unity, since `(x - 1) ^ p = x ^ p - 1`. So every element of finite multiplicative order has order
prime to `p` (`IsOfFinOrder.coprime_orderOf_of_charP`); in a finite field this applies to every
nonzero element.
-/

public section

/-- In a reduced ring of prime characteristic `p`, an element of finite multiplicative order has
order prime to `p`. -/
theorem IsOfFinOrder.coprime_orderOf_of_charP {R : Type*} [Ring R] [IsReduced R] {p : ℕ}
    (hp : p.Prime) [CharP R p] {x : R} (hx : IsOfFinOrder x) : (orderOf x).Coprime p := by
  have := Fact.mk hp
  refine ((Nat.Prime.coprime_iff_not_dvd hp).2 fun hdvd ↦ ?_).symm
  have hpow : (x ^ (orderOf x / p) - 1) ^ p = 0 := by
    rw [sub_pow_char_of_commute _ (Commute.one_right _), one_pow, ← pow_mul,
      Nat.div_mul_cancel hdvd, pow_orderOf_eq_one, sub_self]
  exact pow_ne_one_of_lt_orderOf
    (Nat.div_pos (Nat.le_of_dvd hx.orderOf_pos hdvd) hp.pos).ne'
    (Nat.div_lt_self hx.orderOf_pos hp.one_lt) (sub_eq_zero.1 (eq_zero_of_pow_eq_zero hpow))
