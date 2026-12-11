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
  classical
  unfold indepNum
  congr 1
  ext n
  constructor
  · rintro ⟨s, hs⟩
    rw [induce_eq_coe_induce_top] at hs
    exact ⟨_, (isNIndepSet_induce G).mp hs⟩
  · rintro ⟨s, hs⟩
    by_cases hxs : x ∈ s
    · have hsub : s ⊆ {x} := by
        intro y hy
        by_contra hne
        have hxy : x ≠ y := by simpa [eq_comm] using hne
        exact hs.isIndepSet hxs hy hxy (hx hxy)
      have hseq : s = {x} := Finset.Subset.antisymm hsub (by simpa using hxs)
      have hn : n = 1 := by simpa [hseq] using hs.card_eq.symm
      obtain ⟨y, hy⟩ := exists_ne x
      refine ⟨{⟨y, hy⟩}, ?_, by simp [hn]⟩
      simp [isIndepSet_iff]
    · have hmap : (s.subtype (· ∈ ({x}ᶜ : Set V))).map
          ⟨Subtype.val, Subtype.val_injective⟩ = s := by
        apply Finset.subtype_map_of_mem
        intro y hy
        simpa using fun hyx : y = x ↦ hxs (hyx ▸ hy)
      refine ⟨s.subtype (· ∈ ({x}ᶜ : Set V)), ?_⟩
      rw [induce_eq_coe_induce_top]
      exact (isNIndepSet_induce G).mpr (hmap.symm ▸ hs)

end SimpleGraph
