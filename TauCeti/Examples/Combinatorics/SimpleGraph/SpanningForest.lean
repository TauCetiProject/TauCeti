/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.SpanningForest
import TauCeti.Combinatorics.SimpleGraph.Prufer
import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Spanning trees of the complete graph on four vertices

These examples exercise spanning forests, the exchange criterion and the symmetric exchange
property (`SimpleGraph.IsSpanningForest`, `SimpleGraph.isSpanningForest_exchange_iff`,
`SimpleGraph.IsSpanningForest.exists_symm_exchange`) on the complete graph `⊤` on `Fin 4`.

* The complete graph on four vertices has sixteen spanning trees
  (`TauCeti.Examples.SpanningForest.card_isSpanningForest_top`), each with three edges.
* The star `starGraph 0` with centre `0` is a spanning tree. For distinct leaves `i`, `j`, its
  path from `i` to `j` is `i 0 j`, so the fundamental cycle of the edge `ij` is the triangle
  `i 0 j`: removing `0k` and adding `ij` gives a spanning tree exactly when `k` is `i` or `j`.
  When `ij` is an edge `0j` of the star, only removing `0j` itself works.
  The fundamental cut of the edge `0i` consists of the three edges at `i`: an edge of the
  complete graph has its ends separated in the star without `0i` exactly when one of its ends
  is `i`. So `0k` lies on the fundamental cycle of `ij` exactly when `ij` lies in the
  fundamental cut of `0k`.
* The star and the Hamiltonian path `0 1 2 3` (`pathGraph 4`) are spanning trees, and `23` is an
  edge of the path outside the star. The edges of the star outside the path are `02` and `03`.
  Removing either from the star and adding `23` gives a spanning tree, but only `03` can be added
  back to the path without `23`: adding `02` closes the triangle `0 1 2`. So `03` is the only edge
  that the symmetric exchange can pair with `23`.

## References

* Reinhard Diestel, *Graph Theory*, sixth edition, Springer, 2025, §1.5 and §1.9.
-/

public section

open SimpleGraph

namespace TauCeti.Examples.SpanningForest

/-! ### The sixteen spanning trees -/

/-- The spanning forests of the complete graph on four vertices are its spanning trees. -/
private theorem isSpanningForest_top_iff {F : SimpleGraph (Fin 4)} :
    F.IsSpanningForest ⊤ ↔ F.IsTree :=
  connected_top.isSpanningForest_iff_le_and_isTree.trans (and_iff_right le_top)

/-- The complete graph on four vertices has sixteen spanning trees. -/
theorem card_isSpanningForest_top :
    Nat.card {F : SimpleGraph (Fin 4) // F.IsSpanningForest ⊤} = 16 := by
  -- By Cayley's formula there are `4 ^ (4 - 2)` trees on four vertices.
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ isSpanningForest_top_iff), card_isTree]
  simp

-- Each of them has `4 - 1 = 3` edges.
example {F : SimpleGraph (Fin 4)} (hF : F.IsSpanningForest ⊤) : F.edgeSet.ncard = 3 := by
  have h := hF.ncard_edgeSet_add_card_connectedComponent
  rw [card_connectedComponent_eq_one_iff.mpr connected_top, Nat.card_fin] at h
  omega

/-! ### Fundamental cycles and cuts of a star -/

/-- The star with centre `0` is a spanning tree of the complete graph. -/
private theorem isSpanningForest_starGraph : (starGraph (0 : Fin 4)).IsSpanningForest ⊤ :=
  isSpanningForest_top_iff.mpr (isTree_starGraph 0)

/-- The path `i 0 j` through the centre of the star. -/
private def starPath {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) : (starGraph (0 : Fin 4)).Walk i j :=
  .cons (starGraph_center_adj' hi.symm) (.cons (starGraph_center_adj hj.symm) .nil)

/-- The walk `i 0 j` is a path when `i` and `j` are distinct: it is the path of the star from `i`
to `j`. -/
private theorem starPath_isPath {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    (starPath hi hj).IsPath := by
  simp [starPath, hi, hj.symm, hij]

/-- The edges of the path `i 0 j` are `i0` and `0j`. -/
private theorem starPath_edges {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) :
    (starPath hi hj).edges = [s(i, 0), s(0, j)] :=
  rfl

-- For an edge `ij` of the complete graph and an edge `f` of the star, removing `f` from the star
-- and adding `ij` gives a spanning tree exactly when `f` is `0i` or `0j`. For leaves `i`, `j`,
-- the fundamental cycle of `ij` is the triangle `i 0 j`; when `ij` is itself an edge of the star,
-- only `f = ij` works, giving back the star.
example {i j : Fin 4} (hij : i ≠ j) {f : Sym2 (Fin 4)} (hf : f ∈ (starGraph 0).edgeSet) :
    ((starGraph 0).deleteEdges {f} ⊔ edge i j).IsSpanningForest ⊤ ↔
      f = s(0, i) ∨ f = s(0, j) := by
  have hf0 : f ≠ s(0, 0) := by
    rintro rfl
    simp at hf
  rcases eq_or_ne i 0 with rfl | hi
  · -- The path of the star from `0` to `j` is the edge `0j`.
    rw [isSpanningForest_exchange_iff isSpanningForest_starGraph ((top_adj 0 j).mpr hij) hf
      (p := (starGraph_center_adj hij).toWalk) (by simp [hij])]
    simp [hf0]
  rcases eq_or_ne j 0 with rfl | hj
  · -- The path of the star from `i` to `0` is the edge `i0`.
    rw [isSpanningForest_exchange_iff isSpanningForest_starGraph ((top_adj i 0).mpr hij) hf
      (p := (starGraph_center_adj' hij.symm).toWalk) (by simp [hij])]
    simp [hf0, Sym2.eq_swap]
  rw [isSpanningForest_exchange_iff isSpanningForest_starGraph ((top_adj i j).mpr hij) hf
    (starPath_isPath hi hj hij), starPath_edges]
  simp [Sym2.eq_swap (a := i)]

/-- The leaf `i` is isolated in the star without the edge `0i`. -/
private theorem not_adj_deleteEdges_starGraph {i x : Fin 4} (hi : i ≠ 0) :
    ¬((starGraph 0).deleteEdges {s(0, i)}).Adj i x := by
  rw [deleteEdges_adj, starGraph_adj, Set.mem_singleton_iff, not_and_not_right]
  rintro ⟨-, h | rfl⟩
  exacts [absurd h hi, Sym2.eq_swap]

/-- In the star without the edge `0i`, every vertex other than `i` is joined to the centre. -/
private theorem reachable_zero_deleteEdges_starGraph {i x : Fin 4} (hx : x ≠ i) :
    ((starGraph 0).deleteEdges {s(0, i)}).Reachable x 0 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rfl
  · refine Adj.reachable (deleteEdges_adj.mpr ⟨starGraph_center_adj' hx0.symm, ?_⟩)
    simp [Sym2.eq_swap (a := x), hx, hx0]

/-- The fundamental cut of the edge `0i` of the star consists of the three edges at `i`: an edge
`xy` of the complete graph has its ends separated in the star without `0i` exactly when one of
its ends is `i`. -/
private theorem not_reachable_deleteEdges_starGraph_iff {i x y : Fin 4} (hi : i ≠ 0)
    (hxy : x ≠ y) :
    ¬((starGraph 0).deleteEdges {s(0, i)}).Reachable x y ↔ x = i ∨ y = i := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra! hne
    exact h ((reachable_zero_deleteEdges_starGraph hne.1).trans
      (reachable_zero_deleteEdges_starGraph hne.2).symm)
  · -- A walk from the isolated vertex `i` to another vertex would start with an edge at `i`.
    have key : ∀ z, z ≠ i → ¬((starGraph 0).deleteEdges {s(0, i)}).Reachable i z := by
      rintro z hz ⟨_ | ⟨h, _⟩⟩
      exacts [hz rfl, not_adj_deleteEdges_starGraph hi h]
    rintro (rfl | rfl)
    exacts [key y hxy.symm, fun h ↦ key x hxy h.symm]

-- Fundamental cycles and cuts are dual: for leaves `i ≠ j` and an edge `0k` of the star, `0k` lies
-- on the fundamental cycle of `ij` exactly when `ij` lies in the fundamental cut of `0k`, since
-- both say that `k` is `i` or `j`.
example {i j k : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    s(0, k) ∈ (starPath hi hj).edges ↔ ¬((starGraph 0).deleteEdges {s(0, k)}).Reachable i j := by
  rcases eq_or_ne k 0 with rfl | hk
  · -- The loop `s(0, 0)` is no edge: it is not on the path, and its removal separates nothing.
    simpa [starPath_edges, hi.symm, hj.symm] using
      (reachable_zero_deleteEdges_starGraph hi).trans (reachable_zero_deleteEdges_starGraph hj).symm
  rw [not_reachable_deleteEdges_starGraph_iff hk hij, starPath_edges]
  simp [Sym2.eq_swap (a := i), eq_comm, hk]

/-! ### A symmetric exchange between the star and a Hamiltonian path -/

/-- The Hamiltonian path `0 1 2 3` is a spanning tree of the complete graph. -/
private theorem isSpanningForest_pathGraph : (pathGraph 4).IsSpanningForest ⊤ :=
  isSpanningForest_top_iff.mpr (isTree_pathGraph.mpr (by decide))

/-- The path `0 1 2` of the Hamiltonian path. -/
private def path012 : (pathGraph 4).Walk 0 2 :=
  .cons (v := 1) (pathGraph_adj.mpr (by decide)) (.cons (pathGraph_adj.mpr (by decide)) .nil)

/-- The path `0 1 2 3`, the Hamiltonian path itself. -/
private def path0123 : (pathGraph 4).Walk 0 3 :=
  path012.concat (pathGraph_adj.mpr (by decide))

-- The edge `23` lies on the path and not in the star.
example : s(2, 3) ∈ (pathGraph 4).edgeSet ∧ s(2, 3) ∉ (starGraph (0 : Fin 4)).edgeSet := by
  simp [pathGraph_adj]

-- The edges of the star outside the Hamiltonian path are `02` and `03`.
example {f : Sym2 (Fin 4)} :
    f ∈ (starGraph 0).edgeSet ∧ f ∉ (pathGraph 4).edgeSet ↔ f = s(0, 2) ∨ f = s(0, 3) := by
  induction f using Sym2.ind with
  | _ x y =>
    rw [mem_edgeSet, mem_edgeSet, starGraph_adj, pathGraph_adj]
    decide +revert

-- Both edges `02` and `03` of the star lie on its path `2 0 3`, so removing either of them from
-- the star and adding `23` gives a spanning tree.
example {f : Sym2 (Fin 4)} (hf : f = s(0, 2) ∨ f = s(0, 3)) :
    ((starGraph 0).deleteEdges {f} ⊔ edge 2 3).IsSpanningForest ⊤ := by
  rw [isSpanningForest_exchange_iff isSpanningForest_starGraph ((top_adj 2 3).mpr (by decide))
    (by rcases hf with rfl | rfl <;> simp) (starPath_isPath (by decide) (by decide) (by decide)),
    starPath_edges]
  rcases hf with rfl | rfl <;> simp [Sym2.eq_swap]

/-- Of the two edges `02` and `03`, only `03` lies on the path `0 1 2 3` from `0` to `3`: adding
`02` to the Hamiltonian path without `23` closes the triangle `0 1 2`, while adding `03` gives
the spanning tree with edges `01`, `12` and `03`. -/
private theorem isSpanningForest_pathGraph_exchange_iff {f : Sym2 (Fin 4)}
    (hf : f = s(0, 2) ∨ f = s(0, 3)) :
    ((pathGraph 4).deleteEdges {s(2, 3)} ⊔ fromEdgeSet {f}).IsSpanningForest ⊤ ↔
      f = s(0, 3) := by
  rcases hf with rfl | rfl
  · -- The path `0 1 2` avoids `23`.
    rw [← edge, isSpanningForest_exchange_iff isSpanningForest_pathGraph (by decide)
      (by simp [pathGraph_adj]) (p := path012) (by simp [path012])]
    simp [path012]
  · -- The path `0 1 2 3` runs through `23`.
    rw [← edge, isSpanningForest_exchange_iff isSpanningForest_pathGraph (by decide)
      (by simp [pathGraph_adj]) (p := path0123) (by simp [path0123, path012])]
    simp [path0123, path012]

-- So `03` is the only edge that the symmetric exchange
-- `SimpleGraph.IsSpanningForest.exists_symm_exchange` can pair with `23`: the star without `03`
-- and with `23` is a spanning tree, and so is the path without `23` and with `03`, while for every
-- other `f` one of the two exchanges fails.
example {f : Sym2 (Fin 4)} :
    ((starGraph 0).deleteEdges {f} ⊔ fromEdgeSet {s(2, 3)}).IsSpanningForest ⊤ ∧
      ((pathGraph 4).deleteEdges {s(2, 3)} ⊔ fromEdgeSet {f}).IsSpanningForest ⊤ ↔
      f = s(0, 3) := by
  rw [← edge]
  by_cases hf : f ∈ (starGraph 0).edgeSet
  · -- Removing `f` from the star and adding `23` gives a spanning tree exactly when `f` lies on
    -- the path `2 0 3`, that is, when `f` is `02` or `03`.
    rw [isSpanningForest_exchange_iff isSpanningForest_starGraph ((top_adj 2 3).mpr (by decide))
      hf (starPath_isPath (by decide) (by decide) (by decide)), starPath_edges]
    refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, ?_⟩
    · exact (isSpanningForest_pathGraph_exchange_iff (by simpa [Sym2.eq_swap] using h₁)).mp h₂
    · rintro rfl
      exact ⟨by simp, (isSpanningForest_pathGraph_exchange_iff (.inr rfl)).mpr rfl⟩
  · -- Removing a non-edge `f` leaves the star unchanged, and adding `23` to the star closes the
    -- triangle `0 2 3`: a spanning forest containing the star would be the star itself.
    refine iff_of_false (fun ⟨h, _⟩ ↦ ?_) (by rintro rfl; exact hf (by simp))
    rw [deleteEdges_eq_self.mpr (Set.disjoint_singleton_right.mpr hf)] at h
    have h23 := (edge_le_iff (G := starGraph 0)).mp
      (le_sup_right.trans_eq (h.eq_of_le isSpanningForest_starGraph le_sup_left).symm)
    simp at h23

end TauCeti.Examples.SpanningForest
