/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Torsion
import TauCeti.Algebra.CharP.Unipotent

/-!
# Multiplicative orders in characteristic `p`

A reduced ring of prime characteristic `p`, commutative or not, has no nontrivial `p`-th roots of
unity (`TauCeti.eq_one_of_pow_expChar_pow_eq_one`). So every element of finite multiplicative order
has order prime to `p` (`IsOfFinOrder.coprime_orderOf_of_charP`); in a finite field this applies to
every nonzero element.

A division ring all of whose units have finite order, such as an algebraic extension of a finite
field, has prime characteristic (`CharP.prime_of_isMulTorsion_units`).
-/

public section

/-- In a reduced ring of prime characteristic `p`, an element of finite multiplicative order has
order prime to `p`. -/
theorem IsOfFinOrder.coprime_orderOf_of_charP {R : Type*} [Ring R] [IsReduced R] {p : ℕ}
    (hp : p.Prime) [CharP R p] {x : R} (hx : IsOfFinOrder x) : (orderOf x).Coprime p := by
  have := Fact.mk hp
  refine ((Nat.Prime.coprime_iff_not_dvd hp).2 fun hdvd ↦ ?_).symm
  have hpow : x ^ (orderOf x / p) = 1 :=
    TauCeti.eq_one_of_pow_expChar_pow_eq_one (p := p) (n := 1) (by
      rw [pow_one, ← pow_mul, Nat.div_mul_cancel hdvd, pow_orderOf_eq_one])
  exact pow_ne_one_of_lt_orderOf
    (Nat.div_pos (Nat.le_of_dvd hx.orderOf_pos hdvd) hp.pos).ne'
    (Nat.div_lt_self hx.orderOf_pos hp.one_lt) hpow

/-- A division ring all of whose units have finite order has prime characteristic: otherwise `2`
would be a unit of infinite order. -/
theorem CharP.prime_of_isMulTorsion_units {k : Type*} [DivisionRing k] {p : ℕ} [CharP k p]
    (ht : IsMulTorsion kˣ) : p.Prime := by
  refine (CharP.char_is_prime_or_zero k p).resolve_right ?_
  rintro rfl
  have := CharP.charP_to_charZero k
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 (ht (Units.mk0 (2 : k) two_ne_zero))
  have h2 : (2 : k) ^ n = 1 := by simpa [Units.ext_iff] using h
  exact (Nat.one_lt_two_pow hn.ne').ne' (by exact_mod_cast h2)
