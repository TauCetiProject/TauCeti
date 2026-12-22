/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import TauCeti.Combinatorics.SimpleGraph.Hamiltonian.Toughness
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic

/-!
# Balanced bipartitions of Hamiltonian graphs

Deleting one part of a bipartite graph isolates every vertex of the other part, so it leaves at
least as many components as the other part has vertices
(`SimpleGraph.IsBipartiteWith.ncard_le_card_connectedComponent_induce_compl`). Against the
toughness bounds, this shows that the two parts of a Hamiltonian bipartite graph have equal
cardinality, and that the parts of a bipartite graph with a Hamiltonian path differ in size by at
most one. Thus an unequal bipartition obstructs Hamiltonicity. Nontriviality of the vertex type
excludes the singleton graph, which is Hamiltonian by convention.

Mathlib's `SimpleGraph.IsBipartiteWith` only requires the parts to cover the support of the
graph. No extra covering hypothesis is needed here: a connected graph on a nontrivial vertex
type has no isolated vertices.

For complete bipartite graphs this says that `K_(m, n)` is not Hamiltonian when `m ≠ n` and
`2 ≤ m + n`, and has no Hamiltonian path when `m + 2 ≤ n`.

## Main results

* `SimpleGraph.IsBipartiteWith.ncard_eq_of_isHamiltonian`: the parts of a Hamiltonian bipartite
  graph on at least two vertices have equal size.
* `SimpleGraph.IsBipartiteWith.ncard_le_ncard_add_one_of_isHamiltonian_walk`: the parts of a
  bipartite graph with a Hamiltonian path differ in size by at most one.
* `SimpleGraph.not_isHamiltonian_completeBipartiteGraph` and
  `SimpleGraph.not_exists_isHamiltonian_walk_completeBipartiteGraph`: the corresponding statements
  for complete bipartite graphs.

## References

* J. A. Bondy and U. S. R. Murty, *Graph Theory with Applications*, North-Holland, 1976,
  Theorem 4.2 and Exercises 4.2.1 (b) and 4.2.3.
-/

public section

namespace SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s t : Set V}

/-- The parts of a bipartite graph with a Hamiltonian path differ in size by at most one
(Bondy–Murty, Exercise 4.2.3, applied to a part). A Hamiltonian path visits every vertex, so no
finiteness assumption is needed. -/
theorem IsBipartiteWith.ncard_le_ncard_add_one_of_isHamiltonian_walk
    (hB : G.IsBipartiteWith s t) {a b : V} {p : G.Walk a b} (hp : p.IsHamiltonian) :
    t.ncard ≤ s.ncard + 1 := by
  have := hp.fintype
  classical
  have hcomponents := hp.card_connectedComponent_induce_compl_le_add_one s.toFinset
  rw [Set.coe_toFinset, ← Set.ncard_eq_toFinset_card'] at hcomponents
  exact hB.ncard_le_card_connectedComponent_induce_compl.trans hcomponents

/-- A complete bipartite graph whose second side has at least two more vertices than its first
has no Hamiltonian path. -/
theorem not_exists_isHamiltonian_walk_completeBipartiteGraph {W : Type*} [DecidableEq W]
    (h : Nat.card V + 2 ≤ Nat.card W) :
    ¬∃ (a b : V ⊕ W) (p : (completeBipartiteGraph V W).Walk a b), p.IsHamiltonian := by
  rintro ⟨a, b, p, hp⟩
  have := (IsBipartiteWith.completeBipartiteGraph V W).ncard_le_ncard_add_one_of_isHamiltonian_walk
    hp
  rw [Set.ncard_range_of_injective Sum.inl_injective,
    Set.ncard_range_of_injective Sum.inr_injective] at this
  omega

variable [Fintype V]

/-- The parts of a Hamiltonian bipartite graph on at least two vertices have equal size.
In particular, unequal parts rule out a Hamiltonian cycle (Bondy–Murty, Exercise 4.2.1 (b)). -/
theorem IsBipartiteWith.ncard_eq_of_isHamiltonian [Nontrivial V] (hB : G.IsBipartiteWith s t)
    (hG : G.IsHamiltonian) : s.ncard = t.ncard := by
  classical
  have bound {s t : Set V} (h : G.IsBipartiteWith s t) : t.ncard ≤ s.ncard := by
    obtain ⟨v⟩ := hG.nonempty
    obtain ⟨w, hvw⟩ := hG.connected.preconnected.exists_adj_of_nontrivial v
    have hs : s.Nonempty := by
      rcases h.mem_of_adj hvw with h | h
      · exact ⟨v, h.1⟩
      · exact ⟨w, h.2⟩
    have hcomponents := hG.card_connectedComponent_induce_compl_le
      (S := s.toFinset) (by simpa using hs)
    rw [Set.coe_toFinset, ← Set.ncard_eq_toFinset_card'] at hcomponents
    exact h.ncard_le_card_connectedComponent_induce_compl.trans hcomponents
  exact le_antisymm (bound hB.symm) (bound hB)

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- A complete bipartite graph on at least two vertices with sides of different sizes is not
Hamiltonian. -/
theorem not_isHamiltonian_completeBipartiteGraph (h : Fintype.card V ≠ Fintype.card W)
    (hcard : 2 ≤ Fintype.card V + Fintype.card W) :
    ¬(completeBipartiteGraph V W).IsHamiltonian := by
  have : Nontrivial (V ⊕ W) :=
    Fintype.one_lt_card_iff_nontrivial.1 (by rw [Fintype.card_sum]; omega)
  intro hG
  have := (IsBipartiteWith.completeBipartiteGraph V W).ncard_eq_of_isHamiltonian hG
  rw [Set.ncard_range_of_injective Sum.inl_injective,
    Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card] at this
  exact h this

end SimpleGraph
