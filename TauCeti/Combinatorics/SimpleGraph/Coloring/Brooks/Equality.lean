/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Coloring.OddCycle

import TauCeti.Combinatorics.SimpleGraph.Coloring.Brooks
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Vertex.NonseparatingPair
import TauCeti.Combinatorics.SimpleGraph.Degree
import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.Cycle
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Brooks' theorem and equality in the greedy colouring bound

* `SimpleGraph.Connected.colorable_maxDegree` proves Brooks' theorem. A connected
  finite graph of maximum degree `Δ` can be coloured with `Δ` colours unless it is complete
  or an odd cycle.
* `SimpleGraph.Preconnected.colorable_maxDegree_of_even_card` gives the same colouring bound
  for every preconnected noncomplete graph of even order.
* `SimpleGraph.Connected.chromaticNumber_eq_maxDegree_add_one_iff` characterises the connected
  finite graphs attaining the greedy bound `χ = Δ + 1` as precisely those two families.

The argument combines the greedy colouring lemmas of
`TauCeti.Combinatorics.SimpleGraph.Coloring.Brooks` with the nonseparating pair of neighbours
in Lovász's proof. In the remaining regular case of degree two,
`SimpleGraph.exists_iso_cycleGraph` identifies the graph as a cycle. For the converse we use
the chromatic numbers of complete graphs and odd cycles from
`TauCeti.Combinatorics.SimpleGraph.Coloring.OddCycle`.

## References

* R. L. Brooks, *On colouring the nodes of a network*, 1941.
* J. A. Bondy and U. S. R. Murty, *Graph Theory with Applications*, 1976, §8.2, Theorem 8.4
  and the preceding remark.
* L. Lovász, *Three short proofs in graph theory*, J. Combin. Theory Ser. B 19 (1975), 269–271.
-/

public section

namespace SimpleGraph

variable {V : Type*}

/-- **Brooks' theorem.** A connected finite graph that is neither complete nor an odd cycle
can be coloured with `Δ` colours, where `Δ` is its maximum degree. -/
theorem Connected.colorable_maxDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (htop : G ≠ ⊤) (hodd : ¬G.IsOddCycle) :
    G.Colorable G.maxDegree := by
  have := hG.nonempty
  by_cases hlt : ∃ v, G.degree v < G.maxDegree
  · obtain ⟨v, hv⟩ := hlt
    exact colorable_of_preconnected_of_degree_lt hG.preconnected G.degree_le_maxDegree hv
  by_cases hcut : ∃ x, G.IsCutVertex x
  · obtain ⟨x, hx⟩ := hcut
    exact colorable_of_isCutVertex hG.preconnected G.degree_le_maxDegree hx
  have hreg : G.IsRegularOfDegree G.maxDegree := fun v ↦
    (G.degree_le_maxDegree v).eq_of_not_lt (fun hv ↦ hlt ⟨v, hv⟩)
  by_cases hd : 3 ≤ G.maxDegree
  · obtain ⟨u, v, w, hvu, hvw, huw, hne, hconn⟩ :=
      hG.preconnected.exists_adj_adj_not_adj_ne_preconnected_induce_compl_pair htop
        (not_exists.mp hcut) (hreg.minDegree_eq.symm ▸ hd)
    exact colorable_of_adj_of_adj_of_not_adj G.degree_le_maxDegree hvu hvw huw hne hconn
  -- Noncompleteness gives a vertex with at least two neighbours.
  obtain ⟨u, v, w, hvu, hvw, -, hne⟩ := hG.preconnected.exists_adj_adj_not_adj_ne htop
  have hv := (G.neighborSet_nontrivial_iff_one_lt_degree v).mp
    ⟨u, (G.mem_neighborSet v u).mpr hvu, w, (G.mem_neighborSet v w).mpr hvw, hne⟩
  have h₂ : G.maxDegree = 2 := by
    have := G.degree_le_maxDegree v
    omega
  rw [h₂] at hreg ⊢
  obtain ⟨n, ⟨e⟩⟩ := exists_iso_cycleGraph hG hreg
  have hn : 3 ≤ n := by
    simpa only [e.card_eq, Fintype.card_fin] using hreg.succ_le_card v
  have heven : Even n := Nat.not_odd_iff_even.mp fun ho ↦
    hodd (isOddCycle_iff.mpr ⟨n, hn, ho, ⟨e⟩⟩)
  -- IsBipartite abbreviates colourability with two colours.
  exact (colorable_congr e).mpr (IsBipartite.cycleGraph_of_even heven)

/-- A preconnected noncomplete graph of even order can be coloured with as many colours
as its maximum degree. -/
theorem Preconnected.colorable_maxDegree_of_even_card [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Preconnected) (htop : G ≠ ⊤) (hV : Even (Fintype.card V)) :
    G.Colorable G.maxDegree := by
  have := SimpleGraph.nontrivial_iff.mp (nontrivial_of_ne _ _ htop)
  have hc := (connected_iff G).mpr ⟨hG, inferInstance⟩
  refine hc.colorable_maxDegree htop fun h ↦ Nat.not_odd_iff_even.mpr hV ?_
  simpa only [Nat.card_eq_fintype_card] using h.odd_natCard

/-- A connected finite graph needs one more colour than its maximum degree exactly when
it is complete or an odd cycle. -/
theorem Connected.chromaticNumber_eq_maxDegree_add_one_iff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.chromaticNumber = G.maxDegree + 1 ↔ G = ⊤ ∨ G.IsOddCycle := by
  have := hG.nonempty
  refine ⟨fun h ↦ ?_, chromaticNumber_eq_maxDegree_add_one_of_eq_top_or_isOddCycle⟩
  by_contra! hn
  exact (chromaticNumber_eq_iff_colorable_not_colorable.mp h).2
    (hG.colorable_maxDegree hn.1 hn.2)

-- Connectivity is essential in all three statements. A triangle and an isolated vertex
-- attain the greedy bound without belonging to either exceptional family. This graph has
-- four vertices, so the even-order theorem also needs preconnectedness.
example : let G := (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))
    ¬G.Connected ∧ G ≠ ⊤ ∧ ¬G.IsOddCycle ∧ G.chromaticNumber = 3 ∧ G.maxDegree = 2 := by
  intro G
  have hc : ¬G.Connected := not_connected_sum
  refine ⟨hc, fun h ↦ hc (h.symm ▸ connected_top), fun h ↦ hc h.connected, ?_, ?_⟩
  · simp [G, chromaticNumber_sum, chromaticNumber_top]
  · apply le_antisymm (G.maxDegree_le_of_forall_degree_le 2 ?_)
    · simpa [G, degree_sum_inl, complete_graph_degree] using G.degree_le_maxDegree (.inl 0)
    rintro (v | v) <;> simp [G, degree_sum_inl, degree_sum_inr, complete_graph_degree]

end SimpleGraph
