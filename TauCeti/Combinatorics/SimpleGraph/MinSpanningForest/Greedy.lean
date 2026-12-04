/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.FundamentalCycle

/-!
# Greedy edge colouring for minimum spanning forests

`SimpleGraph.GreedyColouring` records the blue cut rule and red cycle rule of Tarjan,
*Data Structures and Network Algorithms* (1983), Chapter 6, §6.2.
`SimpleGraph.GreedyColouring.blue_forest` shows that the blue edges form a forest.
`SimpleGraph.GreedyColouring.red_of_reachable` uses
`SimpleGraph.IsSpanningForest.fundamentalCycle` to colour an uncoloured edge red when
blue edges already connect its ends.
-/

public section

namespace SimpleGraph

variable {V R : Type*} [Preorder R] {w : Sym2 V → R} {G : SimpleGraph V}

/-- A greedy colouring starts with no coloured edges. It colours a lightest nonred edge leaving
a cut with no blue edge blue, or a heaviest nonblue edge on a red-free cycle red. -/
inductive GreedyColouring (w : Sym2 V → R) (G : SimpleGraph V) :
    Set (Sym2 V) → Set (Sym2 V) → Prop
  | init : GreedyColouring w G ∅ ∅
  | blue {B D : Set (Sym2 V)} (S : Set V) {u v : V} :
      GreedyColouring w G B D → G.Adj u v → u ∈ S → v ∉ S → s(u, v) ∉ D →
      (∀ ⦃x y : V⦄, s(x, y) ∈ B → x ∈ S → y ∈ S) →
      (∀ ⦃x y : V⦄, G.Adj x y → x ∈ S → y ∉ S → s(x, y) ∉ D → w s(u, v) ≤ w s(x, y)) →
      GreedyColouring w G (insert s(u, v) B) D
  | red {B D : Set (Sym2 V)} {a : V} (c : G.Walk a a) {e : Sym2 V} :
      GreedyColouring w G B D → c.IsCycle → e ∈ c.edges → e ∉ B →
      (∀ e' ∈ c.edges, e' ∉ D) →
      (∀ e' ∈ c.edges, e' ∉ B → w e' ≤ w e) →
      GreedyColouring w G B (insert e D)

namespace GreedyColouring

variable {B D : Set (Sym2 V)}

/-- The blue edges form an acyclic subgraph of `G` and no blue edge is red. -/
theorem blue_forest (h : GreedyColouring w G B D) :
    (fromEdgeSet B).IsAcyclic ∧ B ⊆ G.edgeSet ∧ Disjoint B D := by
  induction h with
  | init => simp [fromEdgeSet_empty, isAcyclic_bot]
  | @blue B D S u v _ huv hu hv hnD hclosed _ ih =>
    have hnr : ¬ (fromEdgeSet B).Reachable u v := by
      have mem_of_chain {x : V} (hx : Relation.ReflTransGen (fromEdgeSet B).Adj u x) :
          x ∈ S := by
        induction hx with
        | refl => exact hu
        | tail _ hadj ih =>
          simp only [fromEdgeSet_adj] at hadj
          exact hclosed hadj.1 ih
      exact fun hr ↦ hv (mem_of_chain (((fromEdgeSet B).reachable_iff_reflTransGen u v).mp hr))
    refine ⟨?_, Set.insert_subset_iff.mpr ⟨(mem_edgeSet _).mpr huv, ih.2.1⟩, ?_⟩
    · rw [← Set.singleton_union, fromEdgeSet_union, sup_comm, ← edge]
      exact ih.1.sup_edge_of_not_reachable hnr
    · exact Set.disjoint_insert_left.mpr ⟨hnD, ih.2.2⟩
  | red _ _ _ _ hnB _ _ ih =>
    exact ⟨ih.1, ih.2.1, Set.disjoint_insert_right.mpr ⟨hnB, ih.2.2⟩⟩

/-- If the ends of an uncoloured edge are joined by blue edges, its fundamental cycle has that
edge as its only nonblue edge, so the red rule colours it red. -/
theorem red_of_reachable (h : GreedyColouring w G B D) {u v : V} (huv : G.Adj u v)
    (hnB : s(u, v) ∉ B) (hnD : s(u, v) ∉ D) (hr : (fromEdgeSet B).Reachable u v) :
    GreedyColouring w G B (insert s(u, v) D) := by
  obtain ⟨hacyc, hsub, hdisj⟩ := h.blue_forest
  let F := fromEdgeSet B
  let H := F ⊔ edge u v
  have hFH : F ≤ H := le_sup_left
  have hFG : fromEdgeSet B ≤ G := by
    rw [fromEdgeSet_le]
    exact Set.sdiff_subset.trans hsub
  have heG : edge u v ≤ G := by rw [edge_le_iff]; exact Or.inr huv
  have hHG : H ≤ G := sup_le hFG heG
  have hF : F.IsSpanningForest H := by
    refine ⟨hFH, hacyc, ?_⟩
    ext x y
    refine ⟨fun hxy ↦ hxy.mono hFH, ?_⟩
    have hstep {a b : V} (hab : H.Adj a b) : F.Reachable a b := by
      rcases hab with hb | he
      · exact hb.reachable
      · rcases ((edge_adj ..).mp he).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hr
        · exact hr.symm
    have hchain {z : V} (hz : Relation.ReflTransGen H.Adj x z) : F.Reachable x z := by
      induction hz with
      | refl => exact Reachable.rfl
      | tail _ hadj ih => exact ih.trans (hstep hadj)
    exact fun hxy ↦ hchain ((H.reachable_iff_reflTransGen x y).mp hxy)
  have heuv : (edge u v).Adj u v := by
    rw [edge_adj]
    exact ⟨Or.inl ⟨rfl, rfl⟩, huv.ne⟩
  have hHuv : H.Adj u v := Or.inr heuv
  have hnF : ¬ F.Adj u v := by
    intro ha
    exact hnB ((fromEdgeSet_adj (s := B)).mp ha).1
  have hFB : F.edgeSet ⊆ B := (le_fromEdgeSet_iff F B).mp (le_refl F)
  let c := hF.fundamentalCycle hHuv hnF
  have hedge (e : Sym2 V) : e ∈ (c.val.mapLe hHG).edges ↔
      e = s(u, v) ∨ e ∈ (hF.existsUnique_path hHuv.symm.reachable).choose.edges := by
    rw [Walk.edges_mapLe_eq_edges]
    exact hF.mem_fundamentalCycle_iff hHuv hnF
  refine h.red _ (c.property.mapLe hHG) ((hedge _).2 (.inl rfl)) hnB ?_ ?_
  · intro e he heD
    rcases (hedge e).mp he with rfl | hp
    · exact hnD heD
    · exact Set.disjoint_left.mp hdisj (hFB (Walk.edges_subset_edgeSet _ hp)) heD
  · intro e he heB
    rcases (hedge e).mp he with rfl | hp
    · exact le_rfl
    · exact (heB (hFB (Walk.edges_subset_edgeSet _ hp))).elim

end GreedyColouring

end SimpleGraph
