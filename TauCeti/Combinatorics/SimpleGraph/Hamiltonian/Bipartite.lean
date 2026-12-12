/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import TauCeti.Combinatorics.SimpleGraph.Hamiltonian.Toughness

/-!
# Balanced bipartitions of Hamiltonian graphs

The two parts of a Hamiltonian bipartite graph have equal cardinality. Thus an unequal
bipartition obstructs Hamiltonicity. Nontriviality of the vertex type excludes the singleton
graph, which is Hamiltonian by convention.

Mathlib's `SimpleGraph.IsBipartiteWith` only requires the parts to cover the support of the
graph. No extra covering hypothesis is needed here: a connected graph on a nontrivial vertex
type has no isolated vertices.

## References

* J. A. Bondy and U. S. R. Murty, *Graph Theory with Applications*, North-Holland, 1976,
  Exercise 4.2.1 (b).
-/

public section

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
  {G : SimpleGraph V} {s t : Set V}

/-- The parts of a Hamiltonian bipartite graph on at least two vertices have equal size.
In particular, unequal parts rule out a Hamiltonian cycle (Bondy–Murty, Exercise 4.2.1 (b)). -/
theorem IsBipartiteWith.ncard_eq_of_isHamiltonian (hB : G.IsBipartiteWith s t)
    (hG : G.IsHamiltonian) : s.ncard = t.ncard := by
  classical
  have bound {s t : Set V} (h : G.IsBipartiteWith s t) : t.ncard ≤ s.ncard := by
    obtain ⟨v⟩ := hG.nonempty
    obtain ⟨w, hvw⟩ := hG.connected.preconnected.exists_adj_of_nontrivial v
    have hs : s.Nonempty := by
      rcases h.mem_of_adj hvw with h | h
      · exact ⟨v, h.1⟩
      · exact ⟨w, h.2⟩
    let H := G.induce ((s.toFinset : Set V)ᶜ)
    let f (x : t) : H.ConnectedComponent :=
      H.connectedComponentMk ⟨x, by simpa using Set.disjoint_right.mp h.disjoint x.property⟩
    -- Deleting `s` isolates each vertex of `t`, giving distinct components.
    have hf : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext
      by_contra hne
      have hreach := ConnectedComponent.exact hxy
      obtain ⟨z, hz⟩ := hreach.nonempty_neighborSet_left (by simpa using hne)
      have hzmem := h.symm.mem_of_mem_adj x.property hz
      exact z.property (by simpa using hzmem)
    have hcard := Nat.card_le_card_of_injective f hf
    have hcomponents := hG.card_connectedComponent_induce_compl_le
      (S := s.toFinset) (by simpa using hs)
    rw [Nat.card_coe_set_eq] at hcard
    exact hcard.trans
      (by simpa only [Set.ncard_eq_toFinset_card'] using hcomponents)
  exact le_antisymm (bound hB.symm) (bound hB)

end SimpleGraph
