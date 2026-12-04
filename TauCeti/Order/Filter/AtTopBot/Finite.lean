/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite

/-!
# Finitely many sequences tending to infinity

If finitely many sequences `f · i` tend to infinity, and so does a sequence of indices `ψ`, such
as a subsequence, then after discarding the first `N₀` indices every entry `f (ψ k) i` of every
sequence is at least a given bound `T`
(`TauCeti.exists_forall_le_comp_add_of_tendsto_atTop`). This discards finitely many terms of a
subsequence so that all the parameters it carries are large at once.
-/

public section

open Filter

namespace TauCeti

/-- If finitely many sequences `f · i` tend to infinity, and so does `ψ : ℕ → ℕ`, then past some
shift `N₀` every entry `f (ψ (k + N₀)) i` is at least `T`. -/
theorem exists_forall_le_comp_add_of_tendsto_atTop {ι β : Type*} [Finite ι] [Preorder β]
    {f : ℕ → ι → β} (hf : ∀ i, Tendsto (fun k ↦ f k i) atTop atTop) {ψ : ℕ → ℕ}
    (hψ : Tendsto ψ atTop atTop) (T : β) : ∃ N₀, ∀ k i, T ≤ f (ψ (k + N₀)) i := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (hψ.eventually (eventually_all.2 fun i ↦ (hf i).eventually_ge_atTop T))
  exact ⟨N₀, fun k ↦ hN₀ _ (Nat.le_add_left _ _)⟩

end TauCeti
