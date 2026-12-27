/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Count
import TauCeti.Data.Finset.Range

/-!
# Counting the solutions of a predicate below a bound

For a finite set `D` of natural numbers, `Nat.count (· ∈ D) i` is the number of elements of `D`
below `i` (`Nat.count_mem_eq_card_filter_lt`).

The natural numbers satisfying an antitone predicate `p` form an initial segment, so the numbers
`k < n` satisfying `p` are exactly the numbers `k < Nat.count p n`: the numbers `k < n` satisfying
`p` form a finite lower set, whose elements are the numbers below its cardinality
(`Finset.mem_iff_lt_card_of_isLowerSet`).
-/

public section

/-- For an antitone predicate `p`, the numbers below `Nat.count p n` are the numbers `k < n` which
satisfy `p`. -/
@[simp, grind =]
theorem Nat.lt_count_iff_of_antitone {p : ℕ → Prop} [DecidablePred p] (hp : Antitone p) {k n : ℕ} :
    k < n.count p ↔ k < n ∧ p k := by
  rw [count_eq_card_filter_range, ← Finset.mem_iff_lt_card_of_isLowerSet, Finset.mem_filter,
    Finset.mem_range]
  simp only [Finset.coe_filter, Finset.mem_range]
  exact (IsLowerSet.Iio n).inter (isLowerSet_setOfPred.2 hp)

/-- The number of `k < i` that belong to a finite set `D` is the number of elements of `D` below
`i`. -/
theorem Nat.count_mem_eq_card_filter_lt (D : Finset ℕ) (i : ℕ) :
    Nat.count (· ∈ D) i = (D.filter (· < i)).card := by
  rw [count_eq_card_filter_range]
  congr 1
  ext k
  simp [and_comm]
