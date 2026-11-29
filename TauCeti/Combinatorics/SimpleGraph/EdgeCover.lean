/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ENat.Lattice

/-!
# Edge covers and the edge cover number

An edge cover is a set of edges meeting every vertex. The edge cover number is the infimum of
the sizes of such sets in `ℕ∞`. It is infinite if the graph has an isolated vertex or if the
vertex type is infinite. The API characterizes covers through the support of their generated
graph and transports covers and bounds along graph inclusion.

These notions provide the edge-cover side of Gallai's matching identity.

## References

* A. Schrijver, [*A Course in Combinatorial Optimization*][schrijver2017], §3.1.

[schrijver2017]: https://homepages.cwi.nl/~lex/files/dict.pdf#page=39
-/

public section

open Set

namespace SimpleGraph

variable {V : Type*} {G H : SimpleGraph V} {F F' : Set (Sym2 V)}

/-- An edge cover of `G` is a subset of its edges such that every vertex is incident to some
edge in the subset. -/
def IsEdgeCover (G : SimpleGraph V) (F : Set (Sym2 V)) : Prop :=
  F ⊆ G.edgeSet ∧ ∀ v, ∃ w, s(v, w) ∈ F

/-- A set covers `G` if it consists of edges of `G` and every vertex has an incident edge in it. -/
theorem isEdgeCover_iff :
    G.IsEdgeCover F ↔ F ⊆ G.edgeSet ∧ ∀ v, ∃ w, s(v, w) ∈ F :=
  (Iff.rfl)

/-- Every member of an edge cover of `G` is an edge of `G`. -/
theorem IsEdgeCover.subset_edgeSet (hF : G.IsEdgeCover F) : F ⊆ G.edgeSet :=
  (isEdgeCover_iff.mp hF).1

/-- An edge cover contains an incident edge at every vertex. -/
theorem IsEdgeCover.exists_mem (hF : G.IsEdgeCover F) (v : V) : ∃ w, s(v, w) ∈ F :=
  (isEdgeCover_iff.mp hF).2 v

/-- Adding edges of `G` to an edge cover preserves the edge cover property. -/
theorem IsEdgeCover.mono (hF : G.IsEdgeCover F) (hFF' : F ⊆ F') (hF' : F' ⊆ G.edgeSet) :
    G.IsEdgeCover F' :=
  isEdgeCover_iff.mpr ⟨hF', fun v ↦ (hF.exists_mem v).imp fun _ h ↦ hFF' h⟩

/-- An edge cover of a graph is also an edge cover of any supergraph. -/
theorem IsEdgeCover.of_le (hF : G.IsEdgeCover F) (hGH : G ≤ H) : H.IsEdgeCover F :=
  isEdgeCover_iff.mpr ⟨hF.subset_edgeSet.trans (edgeSet_subset_edgeSet.mpr hGH), hF.exists_mem⟩

/-- The entire edge set is an edge cover precisely when each vertex has a neighbour. -/
@[simp]
theorem isEdgeCover_edgeSet_iff : G.IsEdgeCover G.edgeSet ↔ ∀ v, ∃ w, G.Adj v w := by
  simp [isEdgeCover_iff]

/-- The edge cover number is the infimum of the extended cardinalities of the edge covers.
If there are no edge covers, the infimum is `⊤`. -/
noncomputable def edgeCoverNum (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (F : Set (Sym2 V)) (_ : G.IsEdgeCover F), F.encard

/-- The edge cover number is the infimum over edge covers of the graph. -/
theorem edgeCoverNum_def (G : SimpleGraph V) :
    G.edgeCoverNum = ⨅ (F : Set (Sym2 V)) (_ : G.IsEdgeCover F), F.encard :=
  (rfl)

/-- A lower bound for the edge cover number is a lower bound for every edge cover size. -/
theorem le_edgeCoverNum_iff {n : ℕ∞} :
    n ≤ G.edgeCoverNum ↔ ∀ F, G.IsEdgeCover F → n ≤ F.encard := by
  simp [edgeCoverNum_def]

/-- The edge cover number is at most the size of any edge cover. -/
theorem IsEdgeCover.edgeCoverNum_le (hF : G.IsEdgeCover F) : G.edgeCoverNum ≤ F.encard :=
  le_edgeCoverNum_iff.mp le_rfl F hF

/-- Adding edges to a graph can only decrease its edge cover number. -/
theorem edgeCoverNum_antitone : Antitone (edgeCoverNum : SimpleGraph V → ℕ∞) := by
  intro G H hGH
  exact le_edgeCoverNum_iff.mpr fun F hF ↦ (hF.of_le hGH).edgeCoverNum_le

/-- If every vertex has a neighbour, there is an edge cover attaining the edge cover number. -/
theorem edgeCoverNum_exists (hG : ∀ v, ∃ w, G.Adj v w) :
    ∃ F, G.IsEdgeCover F ∧ F.encard = G.edgeCoverNum := by
  have : Nonempty {F // G.IsEdgeCover F} := ⟨⟨G.edgeSet, isEdgeCover_edgeSet_iff.mpr hG⟩⟩
  obtain ⟨⟨F, hF⟩, hcard⟩ := ENat.exists_eq_iInf fun F : {F // G.IsEdgeCover F} ↦ F.val.encard
  exact ⟨F, hF, by simpa only [edgeCoverNum_def, iInf_subtype] using hcard⟩

/-- A graph with an isolated vertex has infinite edge cover number. -/
theorem edgeCoverNum_eq_top_of_isIsolated {v : V} (hv : G.IsIsolated v) : G.edgeCoverNum = ⊤ := by
  refine top_unique (le_edgeCoverNum_iff.mpr fun F hF ↦ ?_)
  obtain ⟨w, hw⟩ := hF.exists_mem v
  exact (hv w ((mem_edgeSet G).mp (hF.subset_edgeSet hw))).elim

/-- A finite upper bound on the edge cover number is witnessed by an edge cover. -/
theorem edgeCoverNum_le_iff {n : ℕ∞} (hn : n ≠ ⊤) :
    G.edgeCoverNum ≤ n ↔ ∃ F, G.IsEdgeCover F ∧ F.encard ≤ n := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hF, hcard⟩ ↦ hF.edgeCoverNum_le.trans hcard⟩
  have hG : ∀ v, ∃ w, G.Adj v w := by
    intro v
    by_contra hv
    have hiso : G.IsIsolated v := fun w hw ↦ hv ⟨w, hw⟩
    exact hn (top_unique (G.edgeCoverNum_eq_top_of_isIsolated hiso ▸ h))
  obtain ⟨F, hF, hcard⟩ := G.edgeCoverNum_exists hG
  exact ⟨F, hF, hcard.trans_le h⟩

/-- On an empty vertex type the empty set is an edge cover, so the edge cover number is zero. -/
@[simp]
theorem edgeCoverNum_of_isEmpty [IsEmpty V] : G.edgeCoverNum = 0 := by
  have h : G.IsEdgeCover ∅ := isEdgeCover_iff.mpr ⟨empty_subset _, isEmptyElim⟩
  simpa using h.edgeCoverNum_le

/-- The graph formed by the edges of an edge cover has no isolated vertices. -/
theorem IsEdgeCover.exists_adj_fromEdgeSet (hF : G.IsEdgeCover F) (v : V) :
    ∃ w, (fromEdgeSet F).Adj v w := by
  simpa only [← mem_edgeSet, edgeSet_fromEdgeSet_of_subset hF.subset_edgeSet] using
    hF.exists_mem v

/-- An edge cover consists of edges of the graph and generates a graph with full support. -/
theorem isEdgeCover_iff_support_fromEdgeSet :
    G.IsEdgeCover F ↔ F ⊆ G.edgeSet ∧ (fromEdgeSet F).support = univ := by
  refine ⟨fun hF ↦ ⟨hF.subset_edgeSet,
    eq_univ_of_forall fun v ↦ (mem_support _).mpr (hF.exists_adj_fromEdgeSet v)⟩, ?_⟩
  rintro ⟨hsub, hs⟩
  refine isEdgeCover_iff.mpr ⟨hsub, fun v ↦ ?_⟩
  have hv : v ∈ (fromEdgeSet F).support := hs ▸ mem_univ v
  simpa only [mem_support, ← mem_edgeSet, edgeSet_fromEdgeSet_of_subset hsub] using hv

/-- Every edge cover of a graph with infinitely many vertices is infinite. -/
theorem IsEdgeCover.infinite [Infinite V] (hF : G.IsEdgeCover F) : F.Infinite := by
  rw [← edgeSet_fromEdgeSet_of_subset hF.subset_edgeSet,
    infinite_edgeSet_iff_infinite_support, (isEdgeCover_iff_support_fromEdgeSet.mp hF).2]
  exact infinite_univ

/-- On an infinite vertex type, the edge cover number is infinite. -/
@[simp]
theorem edgeCoverNum_eq_top_of_infinite [Infinite V] : G.edgeCoverNum = ⊤ :=
  top_unique (le_edgeCoverNum_iff.mpr fun _ hF ↦ hF.infinite.encard_eq.ge)

end SimpleGraph
