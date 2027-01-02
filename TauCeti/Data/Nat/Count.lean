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
below `i` (`Nat.count_mem_eq_card_filter_lt`). For any predicate, the numbers below `n` that satisfy
it and those that do not are together `n` in number (`Nat.count_not_add_count`).

The natural numbers satisfying an antitone predicate `p` form an initial segment, so the numbers
`k < n` satisfying `p` are exactly the numbers `k < Nat.count p n`: the numbers `k < n` satisfying
`p` form a finite lower set, whose elements are the numbers below its cardinality
(`Finset.mem_iff_lt_card_of_isLowerSet`).

In particular, for a monotone sequence `g` in a linear order with `t ≤ g N`, the number `j` of
indices `k < N` with `g k < t` is the index of the first term which is at least `t`: `t ≤ g j`
(`Monotone.le_apply_count`), and `g j ≤ g k` whenever `t ≤ g k` (`Monotone.apply_count_le`, which
holds in any preorder).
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

/-- If a monotone sequence `g` satisfies `t ≤ g N`, then `t ≤ g j`, where `j` is the number of
indices `k < N` with `g k < t`. -/
theorem Monotone.le_apply_count {α : Type*} [LinearOrder α] {g : ℕ → α} (hg : Monotone g)
    {t : α} {N : ℕ} (ht : t ≤ g N) : t ≤ g (Nat.count (g · < t) N) := by
  by_contra! h
  have hp : Antitone (g · < t) := fun _ _ hkl h ↦ (hg hkl).trans_lt h
  have hN : Nat.count (g · < t) N < N :=
    (Nat.count_le _).lt_of_ne fun h' ↦ (h' ▸ h).not_ge ht
  exact lt_irrefl _ ((Nat.lt_count_iff_of_antitone hp).2 ⟨hN, h⟩)

/-- If a monotone sequence `g` satisfies `t ≤ g k`, then `g j ≤ g k`, where `j` is the number of
indices `i < N` with `g i < t`. -/
theorem Monotone.apply_count_le {α : Type*} [Preorder α] [DecidableLT α] {g : ℕ → α}
    (hg : Monotone g) {t : α} {k : ℕ} (hk : t ≤ g k) (N : ℕ) :
    g (Nat.count (g · < t) N) ≤ g k := by
  have hp : Antitone (g · < t) := fun _ _ hkl h ↦ (hg hkl).trans_lt h
  exact hg (not_lt.1 fun h ↦ ((Nat.lt_count_iff_of_antitone hp).1 h).2.not_ge hk)

/-- The number of `k < i` that belong to a finite set `D` is the number of elements of `D` below
`i`. -/
theorem Nat.count_mem_eq_card_filter_lt (D : Finset ℕ) (i : ℕ) :
    Nat.count (· ∈ D) i = (D.filter (· < i)).card := by
  rw [count_eq_card_filter_range]
  congr 1
  ext k
  simp [and_comm]

/-- The numbers of `k < n` that do not satisfy `p` and of those that do add up to `n`. -/
theorem Nat.count_not_add_count (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    Nat.count (fun k ↦ ¬p k) n + Nat.count p n = n := by
  rw [count_eq_card_filter_range, count_eq_card_filter_range, Nat.add_comm,
    Finset.card_filter_add_card_filter_not, Finset.card_range]
