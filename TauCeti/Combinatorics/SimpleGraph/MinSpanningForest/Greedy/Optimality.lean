/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.MinSpanningForest.Basic
public import TauCeti.Combinatorics.SimpleGraph.MinSpanningForest.Greedy.Basic

/-!
# Optimality of greedy edge colourings

Every greedy colouring extends to a minimum spanning forest containing all blue edges and
no red edges. Consequently, when every edge has been coloured, the blue graph is a minimum
spanning forest. The weights may lie in any linearly ordered commutative monoid with monotone
addition; cancellation is not required, and the graph need not be connected.

The invariant is Tarjan's blue and red rule theorem, from *Data Structures and Network
Algorithms* (1983), Chapter 6, §6.2. Its proof exchanges an edge across the blue rule's cut
or along the red rule's cycle, preserving all earlier colour choices.
-/

public section

namespace SimpleGraph.GreedyColoring

variable {V R : Type*} [Finite V] [AddCommMonoid R] [LinearOrder R]
  [IsOrderedAddMonoid R] {w : Sym2 V → R} {G : SimpleGraph V}
  {B D : Set (Sym2 V)}

private theorem extend_blue {F : SimpleGraph V} (hF : IsMinSpanningForest w F G)
    (hB : B ⊆ F.edgeSet) (hD : Disjoint F.edgeSet D) {S : Set V} {u v : V}
    (huv : G.Adj u v) (hu : u ∈ S) (hv : v ∉ S) (hnD : s(u, v) ∉ D)
    (hclosed : ∀ ⦃x y : V⦄, s(x, y) ∈ B → x ∈ S → y ∈ S)
    (hmin : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ S → y ∉ S → s(x, y) ∉ D →
      w s(u, v) ≤ w s(x, y)) :
    ∃ F', IsMinSpanningForest w F' G ∧ insert s(u, v) B ⊆ F'.edgeSet ∧
      Disjoint F'.edgeSet D := by
  by_cases hFuv : F.Adj u v
  · exact ⟨F, hF, Set.insert_subset_iff.mpr ⟨(mem_edgeSet _).mpr hFuv, hB⟩, hD⟩
  obtain ⟨x, y, hxy, hx, hy, hF'⟩ := hF.isSpanningForest.exists_cut_exchange huv hu hv
  have hxyF : s(x, y) ∈ F.edgeSet := (mem_edgeSet _).mpr hxy
  have hxyD : s(x, y) ∉ D := Set.disjoint_left.mp hD hxyF
  have hxyB : s(x, y) ∉ B := fun he ↦ hy (hclosed he hx)
  have hweight := totalWeight_deleteEdges_sup_edge_le hxyF huv.ne
    (fun h ↦ hFuv (deleteEdges_le _ h)) (hmin (hF.isSpanningForest.le hxy) hx hy hxyD)
  refine ⟨_, hF.of_totalWeight_le hF' hweight, ?_, ?_⟩
  · rw [edgeSet_sup, edgeSet_deleteEdges, edgeSet_edge_of_ne huv.ne]
    intro e he
    rcases he with rfl | he
    · exact .inr rfl
    · exact .inl ⟨hB he, fun h ↦ hxyB (h ▸ he)⟩
  · rw [edgeSet_sup, edgeSet_deleteEdges, edgeSet_edge_of_ne huv.ne]
    exact Set.disjoint_union_left.mpr
      ⟨hD.mono_left Set.sdiff_subset, Set.disjoint_singleton_left.mpr hnD⟩

private theorem extend_red {F : SimpleGraph V} (hF : IsMinSpanningForest w F G)
    (hB : B ⊆ F.edgeSet) (hD : Disjoint F.edgeSet D) {a : V} {c : G.Walk a a}
    (hc : c.IsCycle) {e : Sym2 V} (he : e ∈ c.edges) (hnB : e ∉ B)
    (hnoRed : ∀ e' ∈ c.edges, e' ∉ D)
    (hmax : ∀ e' ∈ c.edges, e' ∉ B → w e' ≤ w e) :
    ∃ F', IsMinSpanningForest w F' G ∧ B ⊆ F'.edgeSet ∧
      Disjoint F'.edgeSet (insert e D) := by
  by_cases heF : e ∈ F.edgeSet
  · obtain ⟨x, y, hxyc, hxy, hF'⟩ := hF.isSpanningForest.exists_cycle_exchange hc he heF
    have hxyF : s(x, y) ∉ F.edgeSet := (mem_edgeSet _).not.mpr hxy
    have hxyB : s(x, y) ∉ B := fun h ↦ hxyF (hB h)
    have hne : s(x, y) ≠ e := fun h ↦ hxyF (h ▸ heF)
    have hweight := totalWeight_deleteEdges_sup_edge_le heF (c.adj_of_mem_edges hxyc).ne
      (fun h ↦ hxy (deleteEdges_le _ h)) (hmax _ hxyc hxyB)
    refine ⟨_, hF.of_totalWeight_le hF' hweight, ?_, ?_⟩
    · rw [edgeSet_sup, edgeSet_deleteEdges]
      exact fun f hf ↦ .inl ⟨hB hf, fun h ↦ hnB (h ▸ hf)⟩
    · rw [edgeSet_sup, edgeSet_deleteEdges,
        edgeSet_edge_of_ne (c.adj_of_mem_edges hxyc).ne]
      refine Set.disjoint_left.mpr ?_
      intro f hf hred
      rcases hf with ⟨hf, hfe⟩ | rfl
      · rcases hred with rfl | hred
        · exact hfe rfl
        · exact Set.disjoint_left.mp hD hf hred
      · rcases hred with heq | hred
        · exact hne heq
        · exact hnoRed _ hxyc hred
  · exact ⟨F, hF, hB, Set.disjoint_insert_right.mpr ⟨heF, hD⟩⟩

/-- **The greedy theorem.** Every greedy edge colouring of a finite graph extends to a
minimum spanning forest containing every blue edge and no red edge. -/
theorem exists_isMinSpanningForest (h : GreedyColoring w G B D) :
    ∃ F, IsMinSpanningForest w F G ∧ B ⊆ F.edgeSet ∧ Disjoint F.edgeSet D := by
  induction h with
  | init =>
    obtain ⟨F, hF⟩ := SimpleGraph.exists_isMinSpanningForest w G
    exact ⟨F, hF, Set.empty_subset _, Set.disjoint_empty _⟩
  | blue S _ huv hu hv hnD hclosed hmin ih =>
    obtain ⟨F, hF, hB, hD⟩ := ih
    exact extend_blue hF hB hD huv hu hv hnD hclosed hmin
  | red c _ hc he hnB hnoRed hmax ih =>
    obtain ⟨F, hF, hB, hD⟩ := ih
    exact extend_red hF hB hD hc he hnB hnoRed hmax

/-- If every edge of a greedy colouring is blue or red, the blue graph is a minimum
spanning forest. -/
theorem isMinSpanningForest_fromEdgeSet (h : GreedyColoring w G B D)
    (hcomplete : G.edgeSet ⊆ B ∪ D) : IsMinSpanningForest w (fromEdgeSet B) G := by
  obtain ⟨F, hF, hB, hD⟩ := h.exists_isMinSpanningForest
  have hFB : F.edgeSet = B := by
    refine Set.Subset.antisymm ?_ hB
    intro e he
    rcases hcomplete (edgeSet_mono hF.isSpanningForest.le he) with hblue | hred
    · exact hblue
    · exact (Set.disjoint_left.mp hD he hred).elim
  rwa [← hFB, fromEdgeSet_edgeSet]

end SimpleGraph.GreedyColoring
