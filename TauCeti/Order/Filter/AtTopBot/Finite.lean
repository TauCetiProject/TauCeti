/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

/-!
# Labeling a subsequence of finite types

A sequence of types with frequently finite, bounded cardinality admits a subsequence whose
members can be labeled by a common finite type `Fin m`.
-/

public section

open Filter

/-- If `X i` is frequently finite of cardinality at most `N`, some strictly increasing
subsequence consists of types equivalent to a common `Fin m` with `m ≤ N`. -/
theorem Filter.Frequently.exists_subseq_equivFin_of_natCard_le {X : ℕ → Type*} {N : ℕ}
    (h : ∃ᶠ i in atTop, Finite (X i) ∧ Nat.card (X i) ≤ N) :
    ∃ m ≤ N, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (∀ i, Fin m ≃ X (φ i)) := by
  have he : ∃ᶠ i in atTop, ∃ m : Fin (N + 1), Finite (X i) ∧ Nat.card (X i) = m :=
    h.mono fun i ⟨hfin, hi⟩ ↦ ⟨⟨Nat.card (X i), Nat.lt_succ_of_le hi⟩, hfin, rfl⟩
  obtain ⟨m, hm⟩ := Filter.frequently_exists.1 he
  obtain ⟨φ, hφ, hcard⟩ := Filter.extraction_of_frequently_atTop hm
  refine ⟨m, Nat.le_of_lt_succ m.isLt, φ, hφ, ⟨fun i ↦ ?_⟩⟩
  have := (hcard i).1
  exact (Finite.equivFinOfCardEq (hcard i).2).symm
