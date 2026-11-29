/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Matching.Basic
public import TauCeti.Combinatorics.SimpleGraph.EdgeCover

/-!
# Edge covers and Gallai's matching identity

A maximal matching extends to an edge cover by adding one edge at each unmatched vertex. This
construction uses `SimpleGraph.Subgraph.maximal_isMatching_iff`: every edge meets the matched
vertices, so an edge chosen at an unmatched vertex has a matched neighbour. It also applies to
the graph formed by the edges of any given edge cover. These two uses yield Gallai's identity,
which equates the sum of the matching and edge cover numbers with the number of vertices in a
graph without isolated vertices.

## References

* A. Schrijver, [*A Course in Combinatorial Optimization*][schrijver2017], §3.1, Theorem 3.1.

[schrijver2017]: https://homepages.cwi.nl/~lex/files/dict.pdf#page=39
-/

public section

open Set

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {F : Set (Sym2 V)}

/-- In a graph without isolated vertices, every maximal matching is contained in an edge cover
such that the extended cardinalities of the matching's edge set and the cover sum to the extended
cardinality of the vertex type. -/
theorem Subgraph.exists_isEdgeCover_superset_encard_add_encard_eq_card_of_maximal_isMatching
    {M : G.Subgraph}
    (hM : Maximal IsMatching M) (hG : ∀ v, ∃ w, G.Adj v w) :
    ∃ F, G.IsEdgeCover F ∧ M.edgeSet ⊆ F ∧
      M.edgeSet.encard + F.encard = ENat.card V := by
  classical
  obtain ⟨hm, hcover⟩ := maximal_isMatching_iff.mp hM
  choose nbr hnbr using hG
  let e (v : V) : Sym2 V := s(v, nbr v)
  have hneigh {v : V} (hv : v ∈ M.vertsᶜ) : nbr v ∈ M.verts :=
    (hcover (hnbr v)).resolve_left hv
  -- Each chosen edge has a unique unmatched endpoint.
  have hinj : InjOn e M.vertsᶜ := by
    intro u hu v hv huv
    rcases Sym2.eq_iff.mp huv with h | h
    · exact h.1
    · exact (hu (h.1 ▸ hneigh hv)).elim
  have hdisj : Disjoint M.edgeSet (e '' M.vertsᶜ) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ he ⟨v, hv, rfl⟩
    exact hv (Subgraph.mem_edgeSet.mp he).fst_mem
  refine ⟨M.edgeSet ∪ e '' M.vertsᶜ, isEdgeCover_iff.mpr ⟨?_, ?_⟩, subset_union_left, ?_⟩
  · refine union_subset M.edgeSet_subset (image_subset_iff.mpr ?_)
    exact fun v _ ↦ (mem_edgeSet G).mpr (hnbr v)
  · intro v
    by_cases hv : v ∈ M.verts
    · obtain ⟨w, hw, -⟩ := hm hv
      exact ⟨w, mem_union_left _ (Subgraph.mem_edgeSet.mpr hw)⟩
    · exact ⟨nbr v, mem_union_right _ (mem_image_of_mem e hv)⟩
  calc
    M.edgeSet.encard + (M.edgeSet ∪ e '' M.vertsᶜ).encard =
        M.edgeSet.encard + (M.edgeSet.encard + M.vertsᶜ.encard) := by
      rw [encard_union_eq hdisj, hinj.encard_image]
    _ = 2 * M.edgeSet.encard + M.vertsᶜ.encard := by rw [two_mul, add_assoc]
    _ = M.verts.encard + M.vertsᶜ.encard := by rw [hm.encard_verts]
    _ = ENat.card V := encard_add_encard_compl M.verts

/-- An edge cover contains a matching whose size plus the cover size is at least the
number of vertices. -/
theorem IsEdgeCover.exists_isMatching_card_le_encard_add_encard (hF : G.IsEdgeCover F) :
    ∃ M : (fromEdgeSet F).Subgraph, M.IsMatching ∧
      ENat.card V ≤ M.edgeSet.encard + F.encard := by
  by_cases htop : F.encard = ⊤
  · exact ⟨⊥, Subgraph.isMatching_bot, by simp [htop]⟩
  have hH := edgeSet_fromEdgeSet_of_subset hF.subset_edgeSet
  have hfin := hH.symm ▸ encard_ne_top_iff.mp htop
  obtain ⟨M, hM⟩ := (fromEdgeSet F).exists_maximal_isMatching
    (matchingNum_ne_top_of_finite_edgeSet hfin)
  obtain ⟨F', hF', -, hcard⟩ :=
    M.exists_isEdgeCover_superset_encard_add_encard_eq_card_of_maximal_isMatching
      hM hF.exists_adj_fromEdgeSet
  exact ⟨M, hM.1, hcard.ge.trans (add_le_add le_rfl
    (encard_le_encard (hH ▸ hF'.subset_edgeSet)))⟩

/-- The size of any edge cover plus the matching number is at least the number of vertices. -/
theorem IsEdgeCover.card_le_matchingNum_add_encard (hF : G.IsEdgeCover F) :
    ENat.card V ≤ G.matchingNum + F.encard := by
  obtain ⟨M, hM, hcard⟩ := hF.exists_isMatching_card_le_encard_add_encard
  have hHG : fromEdgeSet F ≤ G := edgeSet_subset_edgeSet.mp
    ((edgeSet_fromEdgeSet_of_subset hF.subset_edgeSet).trans_subset hF.subset_edgeSet)
  exact hcard.trans (add_le_add
    (hM.encard_edgeSet_le_matchingNum.trans (matchingNum_mono hHG)) le_rfl)

/-- The matching number plus the edge cover number is at least the number of vertices. -/
theorem card_le_matchingNum_add_edgeCoverNum :
    ENat.card V ≤ G.matchingNum + G.edgeCoverNum := by
  rw [edgeCoverNum_def, ENat.add_iInf₂]
  exact le_iInf₂ fun _ hF ↦ hF.card_le_matchingNum_add_encard

/-- **Gallai's matching and edge cover identity.** In a graph with no isolated vertices, the
matching number plus the edge cover number equals the extended cardinality of the vertex type. -/
theorem matchingNum_add_edgeCoverNum (hG : ∀ v, ∃ w, G.Adj v w) :
    G.matchingNum + G.edgeCoverNum = ENat.card V := by
  refine le_antisymm ?_ card_le_matchingNum_add_edgeCoverNum
  by_cases htop : G.matchingNum = ⊤
  · simp [top_unique (htop ▸ matchingNum_le_card (G := G))]
  obtain ⟨M, hM⟩ := G.exists_isMaximumMatching htop
  have hfin := hM.isMatching.finite_edgeSet_of_matchingNum_ne_top htop
  obtain ⟨F, hF, -, hcard⟩ :=
    M.exists_isEdgeCover_superset_encard_add_encard_eq_card_of_maximal_isMatching
      (hM.maximal hfin) hG
  rw [← hcard, hM.encard_edgeSet_eq]
  exact add_le_add_right hF.edgeCoverNum_le _

end SimpleGraph
