/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean

import Mathlib.Data.Set.Finite.Lattice
import TauCeti.Algebra.CharZero.NatCast
import TauCeti.Algebra.Group.Hom.Defs
import TauCeti.Algebra.Order.Ring.IsPowMul

/-!
# Nonarchimedean absolute values on ordered semirings

Order-algebraic characterizations of nonarchimedean absolute values, without reference to real
numbers, completions, or field extensions.

## Main results

* `AbsoluteValue.bddAbove_range_natCast_of_isNonarchimedean`: a nonarchimedean absolute value into
  a linearly ordered semiring is bounded on `ℕ`.
* `AbsoluteValue.isNonarchimedean_trivial`: the trivial absolute value on a semiring without zero
  divisors is nonarchimedean.
* `AbsoluteValue.isNonarchimedean_of_forall_natCast_le_one`: an absolute value on a commutative
  semiring with values in an Archimedean linearly ordered strictly ordered semiring with
  `ExistsAddOfLE` is nonarchimedean if it is at most `1` on `ℕ`.
* `AbsoluteValue.isNonarchimedean_iff_bddAbove_range_natCast`: such an absolute value is
  nonarchimedean if and only if it is bounded on `ℕ`.
* `AbsoluteValue.charZero_of_not_isNonarchimedean`: a commutative semiring carrying an archimedean
  absolute value into such a codomain has characteristic zero.
* `AbsoluteValue.isNonarchimedean_of_charP`: every absolute value on a commutative semiring of
  positive characteristic into such a codomain is nonarchimedean.
-/

public section

namespace AbsoluteValue

/-- A nonarchimedean absolute value into a linearly ordered semiring is bounded on the natural
numbers. -/
theorem bddAbove_range_natCast_of_isNonarchimedean {F S : Type*} [Semiring F] [Semiring S]
    [LinearOrder S] {v : AbsoluteValue F S} (hv : IsNonarchimedean v) :
    BddAbove (Set.range fun n : ℕ ↦ v n) :=
  -- The value at `1` is a bound.
  ⟨v 1, Set.forall_mem_range.2 fun n ↦ by
    simpa only [nsmul_one] using hv.nsmul_le (a := (1 : F)) (n := n) (by simp)⟩

/-- The trivial absolute value on a semiring without zero divisors, with values in a nontrivial
linearly ordered semiring (`IsOrderedRing`), is nonarchimedean. -/
@[simp]
theorem isNonarchimedean_trivial {R S : Type*} [Semiring R] [DecidablePred fun x : R ↦ x = 0]
    [NoZeroDivisors R] [Semiring S] [LinearOrder S] [IsOrderedRing S] [Nontrivial S] :
    IsNonarchimedean (AbsoluteValue.trivial : AbsoluteValue R S) :=
  isNonarchimedean_of_not_isNontrivial (by simp [isNontrivial_iff_ne_trivial])

section CommSemiring

variable {F S : Type*} [CommSemiring F] [Semiring S] [LinearOrder S] [IsStrictOrderedRing S]
  [ExistsAddOfLE S] [Archimedean S] {v : AbsoluteValue F S}

/-- An absolute value on a commutative semiring with values in an Archimedean linearly ordered
strictly ordered semiring with `ExistsAddOfLE` is nonarchimedean if it is at most `1` on the natural
numbers. This is the converse of `IsNonarchimedean.apply_natCast_le_one`. For real-valued absolute
values on fields, both are contained in Mathlib's
`AbsoluteValue.isNonarchimedean_iff_forall_natCast_le_one`. -/
theorem isNonarchimedean_of_forall_natCast_le_one (hv : ∀ n : ℕ, v n ≤ 1) : IsNonarchimedean v :=
  (MulHomClass.isPowMul v).isNonarchimedean_of_forall_natCast_le_one v.add_le
    (fun x y ↦ (map_mul v x y).le) hv

/-- An absolute value on a commutative semiring with values in an Archimedean linearly ordered
strictly ordered semiring with `ExistsAddOfLE` is nonarchimedean if and only if it is bounded on
the natural numbers.

If `v n > 1` for some `n`, then `v` is unbounded on the powers of `n`. The binomial argument for
the reverse implication is `IsPowMul.map_add_le_max_of_commute`. -/
theorem isNonarchimedean_iff_bddAbove_range_natCast :
    IsNonarchimedean v ↔ BddAbove (Set.range fun n : ℕ ↦ v n) := by
  refine ⟨bddAbove_range_natCast_of_isNonarchimedean, fun ⟨B, hB⟩ ↦
    isNonarchimedean_of_forall_natCast_le_one fun n ↦ ?_⟩
  by_contra! hn
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt B hn
  refine (hk.trans_le (pow_le_pow_right₀ hn.le k.le_succ)).not_ge ?_
  simpa only [Nat.cast_pow, TauCeti.map_pow_succ] using hB (Set.mem_range_self (n ^ (k + 1)))

/-- A commutative semiring carrying an archimedean absolute value with values in an Archimedean
linearly ordered strictly ordered semiring with `ExistsAddOfLE` has characteristic zero. -/
theorem charZero_of_not_isNonarchimedean (hv : ¬ IsNonarchimedean v) : CharZero F := by
  by_contra h
  refine hv <| isNonarchimedean_iff_bddAbove_range_natCast.mpr ?_
  simpa only [← Set.range_comp, Function.comp_def] using
    ((TauCeti.finite_range_natCast_iff.mpr h).image v).bddAbove

/-- Every absolute value on a commutative semiring of positive characteristic with values in an
Archimedean linearly ordered strictly ordered semiring with `ExistsAddOfLE` is nonarchimedean. -/
theorem isNonarchimedean_of_charP (p : ℕ) [CharP F p] [NeZero p] (v : AbsoluteValue F S) :
    IsNonarchimedean v := by
  by_contra hv
  have := charZero_of_not_isNonarchimedean hv
  exact NeZero.ne p (CharP.eq F ‹CharP F p› (CharP.ofCharZero F))

end CommSemiring

end AbsoluteValue
