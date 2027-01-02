/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NoncommRing
import TauCeti.Algebra.BigOperators.Finset.Powerset

/-!
# Sums over subsets weighted by the cardinality

Giving each nonempty subset `T` of a finite set `A` the weight `(#T - 1) * r` is the bookkeeping
behind character-sum estimates: expanding a product over `A` gives one term for each subset, and
Weil's bound for a product of `#T` shifts is `(#T - 1) √q`. The sum over pairs of shifts is often
known exactly, so here the subsets with two elements have a weight `s` of their own.

## Main results

* `Finset.sum_powerset_erase_empty_ite_card_eq_two`: the total weight, in any ring.
-/

public section

namespace Finset

/-- Give a nonempty subset `T` of `A` the weight `s` if it has two elements and `(#T - 1) * r`
otherwise. The total weight is
`(#A * 2 ^ (#A - 1) - 2 ^ #A + 1 - (#A).choose 2) * r + (#A).choose 2 * s`. -/
theorem sum_powerset_erase_empty_ite_card_eq_two {ι R : Type*} [DecidableEq ι] [Ring R]
    (A : Finset ι) (r s : R) :
    ∑ T ∈ A.powerset.erase ∅, (if #T = 2 then s else ((#T : R) - 1) * r) =
      ((#A : R) * 2 ^ (#A - 1) - 2 ^ #A + 1 - (#A).choose 2) * r + (#A).choose 2 * s := by
  have hcard : ∑ T ∈ A.powerset, (#T : R) = (#A : R) * 2 ^ (#A - 1) := by
    exact_mod_cast congrArg (Nat.cast (R := R)) A.sum_powerset_card
  have hpairs : ∑ T ∈ A.powerset, (if #T = 2 then s - r else 0) = (#A).choose 2 * (s - r) := by
    rw [← sum_filter, ← powersetCard_eq_filter, sum_const, card_powersetCard, nsmul_eq_mul]
  -- On pairs `(#T - 1) * r` is `r`, so `s - r` corrects it to `s`.
  have hterm (T : Finset ι) : (if #T = 2 then s else ((#T : R) - 1) * r) =
      ((#T : R) - 1) * r + if #T = 2 then s - r else 0 := by
    split_ifs with h
    · rw [h, Nat.cast_ofNat, show (2 : R) - 1 = 1 by norm_num, one_mul, add_sub_cancel]
    · rw [add_zero]
  have hones : ∑ _T ∈ A.powerset, (1 : R) = 2 ^ #A := by simp
  rw [sum_erase_eq_sub (empty_mem_powerset A), sum_congr rfl fun T _ ↦ hterm T, sum_add_distrib,
    hpairs, ← sum_mul, sum_sub_distrib, hcard, hones]
  simp only [card_empty, Nat.cast_zero, zero_sub, OfNat.zero_ne_ofNat, ite_false]
  noncomm_ring

end Finset
