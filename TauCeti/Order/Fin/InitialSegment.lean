/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Preorder.Chain
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.Order.Fin.Basic

/-!
# Chains of sets as initial segments

The sets of a chain of subsets of a finite type with `n` elements become initial segments of
`Fin n` under a common enumeration of the type: list the elements by the number of sets of the
chain containing them, in decreasing order.

## Main results

* `IsChain.exists_equiv_fin_forall_mem_iff_lt`: the enumeration.
-/

public section

/-- A chain of subsets of a type with `n` elements consists of initial segments for a suitable
enumeration of the type by `Fin n`. -/
theorem IsChain.exists_equiv_fin_forall_mem_iff_lt {α : Type*} [Finite α] {n : ℕ}
    {C : Set (Set α)} (hC : IsChain (· ⊆ ·) C) (hn : Nat.card α = n) :
    ∃ e : α ≃ Fin n, ∀ S ∈ C, ∃ t : Fin (n + 1), ∀ a, a ∈ S ↔ (e a).castSucc < t := by
  let e₀ : α ≃ Fin n := Finite.equivFinOfCardEq hn
  -- Sort the elements by the number of sets containing them, in decreasing order.
  let F (k : Fin n) : ℕ := {S ∈ C | e₀.symm k ∈ S}.ncard
  let e : α ≃ Fin n := e₀.trans (Tuple.sortDesc F).symm
  have he : Antitone fun k ↦ {S ∈ C | e.symm k ∈ S}.ncard := Tuple.antitone_sortDesc F
  refine ⟨e, fun S hS ↦ ?_⟩
  obtain ⟨t, ht⟩ := Fin.exists_forall_iff_val_lt (Q := fun k ↦ e.symm k ∈ S) fun k l hkl hl ↦ by
    by_contra hk
    -- Every set of the chain containing `e.symm k` contains `S`, hence `e.symm l`. The set `S`
    -- itself contains only `e.symm l`.
    refine (he hkl).not_gt (Set.ncard_lt_ncard (Set.ssubset_iff_exists.2
      ⟨fun T hT ↦ ⟨hT.1, ?_⟩, S, ⟨hS, hl⟩, fun h ↦ hk h.2⟩))
    exact (hC.total hS hT.1).elim (fun hST ↦ hST hl) fun hTS ↦ absurd (hTS hT.2) hk
  exact ⟨t, fun a ↦ by simpa [Fin.lt_def] using ht (e a)⟩
