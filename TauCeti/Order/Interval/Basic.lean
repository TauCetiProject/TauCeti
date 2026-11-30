/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Basic

/-!
# Decidable membership for nonempty closed intervals

Membership in a `NonemptyInterval α` is given by `s.fst ≤ a ∧ a ≤ s.snd`. When those endpoint
comparisons are decidable, membership is decidable as well.
-/

public section

namespace NonemptyInterval

/-- Membership in a nonempty closed interval is decidable when the endpoint comparisons are. -/
instance decidableMem {α : Type*} [Preorder α] {a : α} {s : NonemptyInterval α}
    [Decidable (s.fst ≤ a)] [Decidable (a ≤ s.snd)] : Decidable (a ∈ s) :=
  decidable_of_iff' (s.fst ≤ a ∧ a ≤ s.snd) mem_def

end NonemptyInterval

namespace Set

/-- Any closed interval `[i, j]` is covered by `[k, j] ∪ [i, m] ∪ [m, k]` for any `m, k`. -/
theorem Icc_subset_Icc_union_Icc_union_Icc {α : Type*} [LinearOrder α] (i j m k : α) :
    Icc i j ⊆ Icc k j ∪ Icc i m ∪ Icc m k := by
  intro x hx
  by_cases h1 : k ≤ x
  · exact Or.inl (Or.inl ⟨h1, hx.2⟩)
  · by_cases h2 : x ≤ m
    · exact Or.inl (Or.inr ⟨hx.1, h2⟩)
    · exact Or.inr ⟨le_of_not_ge h2, le_of_not_ge h1⟩

end Set
