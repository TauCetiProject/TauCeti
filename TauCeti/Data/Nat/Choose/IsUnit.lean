/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Data.Nat.Cast.Prod
import TauCeti.Data.Nat.Choose.Digits

/-!
# Binomial coefficients that cast to units

All unit conditions below refer to the casts of natural numbers into a semiring.
In prime characteristic, the base-`p` digits give an exact test for a single row.

## Main results

* `IsUnit.natCast_choose_of_natCast_factorial`: if `n !` is a unit, so is every `m.choose k`
  with `k ≤ m ≤ n`.
* `Nat.forall_isUnit_natCast_choose_iff_isUnit_factorial`: the converse also holds.
* `Nat.forall_isUnit_natCast_choose_iff_of_charP`: in prime characteristic `p`, every
  `n.choose k` with `k ≤ n` is a unit exactly when `n + 1 = (a + 1) pᵐ` with `a < p`.
-/

public section

/-- If `n !` is a unit in a semiring, then so is every binomial coefficient `m.choose k` with
`k ≤ m ≤ n`. -/
theorem IsUnit.natCast_choose_of_natCast_factorial {A : Type*} [Semiring A] {n : ℕ}
    (hn : IsUnit (n.factorial : A)) {m k : ℕ} (hm : m ≤ n) (hk : k ≤ m) :
    IsUnit (m.choose k : A) := by
  apply hn.natCast_of_dvd
  refine dvd_trans ?_ (Nat.factorial_dvd_factorial hm)
  rw [← Nat.choose_mul_factorial_mul_factorial hk, mul_assoc]
  exact Nat.dvd_mul_right _ _

/-- All binomial coefficients `m.choose k` with `k ≤ m ≤ n` are units in a semiring exactly when
`n !` is. -/
theorem Nat.forall_isUnit_natCast_choose_iff_isUnit_factorial {A : Type*} [Semiring A] {n : ℕ} :
    (∀ m ≤ n, ∀ k ≤ m, IsUnit (m.choose k : A)) ↔ IsUnit (n.factorial : A) := by
  refine ⟨fun h ↦ ?_, fun h m hm k hk ↦ h.natCast_choose_of_natCast_factorial hm hk⟩
  rw [Nat.factorial_eq_prod_range_add_one, IsUnit.natCast_prod_iff]
  intro i hi
  simpa only [Nat.choose_one_right] using h (i + 1) (Finset.mem_range.mp hi) 1 (Nat.succ_pos i)

/-- In a semiring of prime characteristic `p`, every `n.choose k` with `k ≤ n` casts to a unit
iff `n + 1 = (a + 1) pᵐ` with `a < p`. This is the unit form of `Nat.forall_not_dvd_choose_iff`. -/
theorem Nat.forall_isUnit_natCast_choose_iff_of_charP (p : ℕ) [Fact p.Prime] (A : Type*)
    [Semiring A] [CharP A p] (n : ℕ) :
    (∀ k ≤ n, IsUnit (n.choose k : A)) ↔ ∃ a < p, ∃ m, n + 1 = (a + 1) * p ^ m := by
  rw [← Nat.forall_not_dvd_choose_iff]
  have hp : p.Prime := Fact.out
  have := CharP.nontrivial_of_char_ne_one (R := A) hp.ne_one
  exact ⟨fun h k hk hd ↦ (h k hk).ne_zero ((CharP.cast_eq_zero_iff A p _).mpr hd),
    fun h k hk ↦ TauCeti.isUnit_natCast_of_not_dvd hp (h k hk)⟩
