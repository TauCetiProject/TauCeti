/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Countable

import Mathlib.Data.Set.FiniteExhaustion

/-!
# Monotone `Finset` exhaustions of countable sets and types

Mathlib's `Set.Countable.finiteExhaustion` exhausts a countable set by an increasing sequence of
finite sets. This file packages the corresponding existence statements in `Finset` form for any
countable set (`Set.Countable.exists_monotone_finset_exhaustion`) and any countable type
(`Countable.exists_monotone_finset_exhaustion`).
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

end Set.Countable

namespace Countable

/-- Every countable type is covered by a monotone sequence of `Finset`s. -/
theorem exists_monotone_finset_exhaustion (α : Type*) [Countable α] :
    ∃ S : ℕ → Finset α, Monotone S ∧ ∀ a, ∃ n, a ∈ S n := by
  obtain ⟨S, hS, _, hcov⟩ := (Set.countable_univ (α := α)).exists_monotone_finset_exhaustion
  exact ⟨S, hS, fun a ↦ hcov a (Set.mem_univ a)⟩

end Countable
