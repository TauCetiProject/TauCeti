/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Countable
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Data.Set.FiniteExhaustion
import TauCeti.Data.Finset.Sort

/-!
# Monotone `Finset` exhaustions of countable sets and types

Mathlib's `Set.Countable.finiteExhaustion` exhausts a countable set by an increasing sequence of
finite sets. This file packages the corresponding existence statements in `Finset` form for any
countable set (`Set.Countable.exists_monotone_finset_exhaustion`) and any countable type
(`Countable.exists_monotone_finset_exhaustion`).

In a linear order, for a countable subset of an interval `[a, b]` with `a ≤ b` there are finite
grids `a = g m 0 ≤ g m 1 ≤ ⋯ ≤ g m (N m) = b` such that every point of the subset belongs to all
but finitely many of them (`Set.Countable.exists_monotone_grid_exhaustion_of_subset_Icc`).
-/

public section

namespace Set.Countable

/-- Every countable set `s` is covered by a monotone sequence of `Finset`s contained in `s`. -/
theorem exists_monotone_finset_exhaustion {α : Type*} {s : Set α} (hs : s.Countable) :
    ∃ S : ℕ → Finset α, Monotone S ∧ (∀ n, (S n : Set α) ⊆ s) ∧ ∀ a ∈ s, ∃ n, a ∈ S n := by
  classical
  let K := hs.finiteExhaustion
  refine ⟨fun n ↦ (K.finite n).toFinset, fun m n hmn a ha ↦
    (K.finite n).mem_toFinset.2 (K.mono hmn ((K.finite m).mem_toFinset.1 ha)), fun n a ha ↦ ?_,
    fun a ha ↦ ?_⟩
  · exact K.iUnion_eq ▸ Set.mem_iUnion.2 ⟨n, (K.finite n).mem_toFinset.1 ha⟩
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (K.iUnion_eq.symm ▸ ha)
    exact ⟨n, (K.finite n).mem_toFinset.2 hn⟩

/-- **Exhaustion by finite grids.** For a countable subset `s` of an interval `[a, b]`, `a ≤ b`, of
a linear order there are finite grids `a = g m 0 ≤ g m 1 ≤ ⋯ ≤ g m (N m) = b` such that every point
of `s` belongs to all but finitely many of them. -/
theorem exists_monotone_grid_exhaustion_of_subset_Icc {α : Type*} [LinearOrder α] {s : Set α}
    (hs : s.Countable) {a b : α} (hab : a ≤ b) (hsab : s ⊆ Icc a b) :
    ∃ (g : ℕ → ℕ → α) (N : ℕ → ℕ), (∀ m, Monotone (g m)) ∧ (∀ m, g m 0 = a) ∧
      (∀ m, g m (N m) = b) ∧ ∀ x ∈ s, ∃ m₀, ∀ m ≥ m₀, ∃ k ≤ N m, g m k = x := by
  obtain ⟨S, hS, hSs, hcov⟩ := hs.exists_monotone_finset_exhaustion
  have hIcc (m : ℕ) : ∀ x ∈ insert a (insert b (S m)), x ∈ Icc a b := by
    simp only [Finset.mem_insert, forall_eq_or_imp]
    exact ⟨left_mem_Icc.2 hab, right_mem_Icc.2 hab, fun x hx ↦ hsab (hSs m hx)⟩
  choose g hmono _ _ himage hmin hmax using
    fun m ↦ (insert a (insert b (S m))).exists_strictMonoOn_Iic_surj (Finset.insert_nonempty _ _)
  refine ⟨g, fun m ↦ (insert a (insert b (S m))).card - 1, hmono, fun m ↦ ?_, fun m ↦ ?_,
    fun x hx ↦ ?_⟩
  · exact (hmin m).trans (le_antisymm (Finset.min'_le _ _ (by simp))
      (Finset.le_min' _ _ _ fun x hx ↦ (hIcc m x hx).1))
  · exact (hmax m).trans (le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ (hIcc m x hx).2)
      (Finset.le_max' _ _ (by simp)))
  · obtain ⟨m₀, hm₀⟩ := hcov x hx
    refine ⟨m₀, fun m hm ↦ ?_⟩
    simpa only [mem_image, mem_Iic] using (himage m).ge (by simp [hS hm hm₀])

end Set.Countable

namespace Countable

/-- Every countable type is covered by a monotone sequence of `Finset`s. -/
theorem exists_monotone_finset_exhaustion (α : Type*) [Countable α] :
    ∃ S : ℕ → Finset α, Monotone S ∧ ∀ a, ∃ n, a ∈ S n := by
  obtain ⟨S, hS, _, hcov⟩ := (Set.countable_univ (α := α)).exists_monotone_finset_exhaustion
  exact ⟨S, hS, fun a ↦ hcov a (Set.mem_univ a)⟩

end Countable
