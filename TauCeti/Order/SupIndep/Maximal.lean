/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.CompactlyGenerated.Basic
import TauCeti.Order.SupIndep

/-!
# Maximal independent subfamilies

In a compactly generated lattice every set has a maximal independent subset. In a modular
lattice a nonzero element disjoint from its supremum would extend that subset.
-/

public section

variable {L : Type*} [CompleteLattice L]

/-- Every set in a compactly generated lattice has a maximal independent subset. -/
theorem Set.exists_maximal_sSupIndep [IsCompactlyGenerated L] (s : Set L) :
    ∃ t : Set L, Maximal (fun t ↦ t ⊆ s ∧ sSupIndep t) t := by
  refine zorn_subset {t : Set L | t ⊆ s ∧ sSupIndep t} fun c hc hchain ↦ ?_
  exact ⟨⋃₀ c, ⟨Set.sUnion_subset fun _ ht ↦ (hc ht).1,
    iSupIndep_sUnion_of_directed hchain.directedOn fun _ ht ↦ (hc ht).2⟩,
    fun _ ↦ Set.subset_sUnion_of_mem⟩

/-- A member disjoint from the supremum can be adjoined to an independent family. -/
theorem sSupIndep.insert [IsModularLattice L] {s : Set L} (hs : sSupIndep s)
    {x : L} (hx : Disjoint x (sSup s)) : sSupIndep (insert x s) := by
  have hx' : Disjoint (⨆ _ : Unit, x) (⨆ y : s, (y : L)) := by
    rwa [iSup_const, ← sSup_eq_iSup']
  have hi := (iSupIndep_subsingleton _).sum_elim ((sSupIndep_iff s).mp hs) hx'
  apply hi.sSupIndep_range.mono
  rintro y (rfl | hy)
  · exact ⟨Sum.inl (), rfl⟩
  · exact ⟨Sum.inr ⟨y, hy⟩, rfl⟩
