/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Pairwise.Lattice
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.Zorn

/-!
# Frames and complete Boolean algebras

This file adds facts about frames and complete Boolean algebras that are not in Mathlib.

In a complete Boolean algebra every set `s` has a *disjoint refinement with the same supremum*: a
pairwise disjoint set `t`, each member of which lies below some member of `s`, with
`sSup t = sSup s` (`exists_pairwiseDisjoint_isCofinalFor_sSup_eq`). It is obtained from a maximal
pairwise disjoint set below `s`, by Zorn's lemma.

This is the step that turns an arbitrary supremum into a supremum over an antichain, as in the
proof of the maximum principle for Boolean-valued models, where a witness is glued together
along such an antichain.

## Main declarations

* `TauCeti.le_iSup_inf_of_le_iSup`: in a frame, an element below the supremum of a family lies
  below the supremum of its meets with the members of the family.
* `TauCeti.exists_pairwiseDisjoint_isCofinalFor_sSup_eq`: in a complete Boolean algebra, every
  set has a pairwise disjoint refinement with the same supremum.

## References

* John L. Bell, *Set Theory: Boolean-Valued Models and Independence Proofs*, third edition,
  Oxford University Press (2005), Chapter 1.
-/

public section

open Set

namespace TauCeti

/-- In a frame, an element `a ≤ ⨆ k, f k` lies below the supremum of its meets `a ⊓ f k` with the
members of `f`. For opens of a space: an open inside the union of a family is covered by its
intersections with the members of the family. -/
theorem le_iSup_inf_of_le_iSup {α : Type*} {ι : Sort*} [Order.Frame α] {a : α} {f : ι → α}
    (h : a ≤ ⨆ k, f k) : a ≤ ⨆ k, a ⊓ f k :=
  (le_inf le_rfl h).trans (inf_iSup_eq a f).le

variable {α : Type*} [CompleteBooleanAlgebra α]

/-- In a complete Boolean algebra, every set `s` has a pairwise disjoint refinement with the same
supremum: a pairwise disjoint set `t`, each member of which lies below some member of `s`, with
`sSup t = sSup s`. -/
theorem exists_pairwiseDisjoint_isCofinalFor_sSup_eq (s : Set α) :
    ∃ t : Set α, t.PairwiseDisjoint id ∧ IsCofinalFor t s ∧ sSup t = sSup s := by
  obtain ⟨t, ht⟩ := zorn_subset {t : Set α | t.PairwiseDisjoint id ∧ IsCofinalFor t s}
    fun c hc hchain ↦ ⟨⋃₀ c, ⟨(pairwiseDisjoint_sUnion hchain.directedOn).2 fun u hu ↦ (hc hu).1,
      fun _ ⟨u, hu, ha⟩ ↦ (hc hu).2 ha⟩, fun _ hu ↦ subset_sUnion_of_mem hu⟩
  refine ⟨t, ht.prop.1, ht.prop.2, le_antisymm (sSup_le fun a ha ↦ ?_) (sSup_le fun b hb ↦ ?_)⟩
  · obtain ⟨b, hb, hab⟩ := ht.prop.2 ha
    exact hab.trans (le_sSup hb)
  -- Otherwise the part of `b` outside `sSup t` is nonzero and could be added to `t`.
  by_contra hbt
  have hdisj : ∀ a ∈ t, Disjoint (b ⊓ (sSup t)ᶜ) a := fun a ha ↦
    disjoint_compl_left.mono inf_le_right (le_sSup ha)
  have hne : b ⊓ (sSup t)ᶜ ∉ t := fun h ↦ hbt <| disjoint_compl_right_iff.1 <|
    disjoint_iff.2 (disjoint_self.1 (hdisj _ h))
  have hins : insert (b ⊓ (sSup t)ᶜ) t ∈
      {t : Set α | t.PairwiseDisjoint id ∧ IsCofinalFor t s} := by
    refine ⟨ht.prop.1.insert fun a ha _ ↦ hdisj a ha, ?_⟩
    rintro a (rfl | ha)
    · exact ⟨b, hb, inf_le_left⟩
    · exact ht.prop.2 ha
  have heq : t = insert (b ⊓ (sSup t)ᶜ) t := ht.eq_of_subset hins (subset_insert _ t)
  exact hne ((Set.ext_iff.1 heq _).2 (mem_insert _ t))

end TauCeti
