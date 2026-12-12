/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Clique.Basic

/-!
# Independence number and universal vertices

Deleting a universal vertex from a graph with at least two vertices preserves its
independence number: an independent set containing that vertex is a singleton, while every
other independent set survives the deletion.

Together with the corresponding connectivity formula, this is used to pass from sufficient
conditions for Hamilton cycles to conditions for Hamilton paths by adjoining a universal vertex;
see Diestel, *Graph Theory*, Section 10.1.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {x : V}

/-- Deleting a universal vertex from a graph with at least two vertices preserves the
independence number. The size assumption excludes a single vertex, whose deletion is empty. -/
theorem IsUniversal.indepNum_induce_compl_singleton [Nontrivial V]
    (hx : G.IsUniversal x) : (G.induce {x}ᶜ).indepNum = G.indepNum := by
  unfold indepNum
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, exists_isNIndepSet_induce_iff, Set.subset_compl_singleton_iff,
    Finset.mem_coe]
  refine ⟨fun ⟨s, _, hs⟩ ↦ ⟨s, hs⟩, ?_⟩
  rintro ⟨s, hs⟩
  by_cases hxs : x ∈ s
  · have hseq : s = {x} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hxs, fun y hy ↦ ?_⟩
      symm
      by_contra hne
      exact hs.isIndepSet hxs hy hne (hx hne)
    obtain ⟨y, hy⟩ := exists_ne x
    refine ⟨{y}, by simpa using hy.symm, ?_, ?_⟩
    · simp [isIndepSet_iff]
    · simpa [hseq] using hs.card_eq
  · exact ⟨s, hxs, hs⟩

end SimpleGraph
