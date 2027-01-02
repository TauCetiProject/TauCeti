/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Ear.Open
public import TauCeti.Examples.Combinatorics.SimpleGraph.Connectivity.STNumbering

/-!
# Examples of open ear decompositions on the diamond graph

This file exercises the public API of open ear decompositions on the four-cycle with a diagonal
(the diamond graph `TauCeti.STNumberingExample.diamond = (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(1, 3)}`):

* an explicit open ear decomposition (`diamondFourCycleEarDecomposition`) starting from the
  spanning four-cycle `0 - 1 - 2 - 3 - 0` and adjoining the diagonal `0 - 2` as a single-edge open
  ear (a chord with no internal vertices);
* an explicit open ear decomposition (`diamondTriangleEarDecomposition`) starting from the
  triangle `0 - 1 - 2 - 0` and adjoining the two-edge path `0 - 3 - 2` through vertex `3` as an
  open ear;
* certification of `2`-vertex-connectivity, `2`-edge-connectivity, and prescribed-edge open ear
  decompositions through the public characterization theorems.
-/

public section

namespace TauCeti.Examples.DiamondEar

open SimpleGraph TauCeti.STNumberingExample

private theorem diamond_adj_01 : diamond.Adj 0 1 := by simp [diamond, deleteEdges_adj]
private theorem diamond_adj_12 : diamond.Adj 1 2 := by simp [diamond, deleteEdges_adj]
private theorem diamond_adj_23 : diamond.Adj 2 3 := by simp [diamond, deleteEdges_adj]
private theorem diamond_adj_30 : diamond.Adj 3 0 := by simp [diamond, deleteEdges_adj]
private theorem diamond_adj_02 : diamond.Adj 0 2 := by simp [diamond, deleteEdges_adj]
private theorem diamond_adj_20 : diamond.Adj 2 0 := by simp [diamond, deleteEdges_adj]
private theorem diamond_adj_03 : diamond.Adj 0 3 := by simp [diamond, deleteEdges_adj]
private theorem diamond_adj_32 : diamond.Adj 3 2 := by simp [diamond, deleteEdges_adj]

/-- The spanning four-cycle `0 - 1 - 2 - 3 - 0` in `diamond`. -/
def diamondFourCycleWalk : diamond.Walk 0 0 :=
  Walk.cons diamond_adj_01
    (Walk.cons diamond_adj_12
      (Walk.cons diamond_adj_23
        (Walk.cons diamond_adj_30 .nil)))

/-- `diamondFourCycleWalk` is a cycle. -/
theorem isCycle_diamondFourCycleWalk : diamondFourCycleWalk.IsCycle := by
  rw [diamondFourCycleWalk, Walk.cons_isCycle_iff]
  exact ⟨by simp [Walk.cons_isPath_iff], by simp⟩

/-- The diagonal `0 - 2` as a single-edge open ear over `diamondFourCycleWalk`. -/
def diamondChordEar : diamond.Ear diamondFourCycleWalk.toSubgraph :=
  Ear.«open» diamond_adj_02.toWalk (Walk.IsPath.cons .nil (by simp))
    (by simp [diamondFourCycleWalk]) (by simp [diamondFourCycleWalk]) (by decide)
    (fun w hw h0 h2 ↦ by
      simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hw
      exact (hw.elim h0 h2).elim)
    (fun e he ↦ by
      simp only [Adj.toWalk, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false] at he
      subst he
      rw [Walk.edgeSet_toSubgraph, Walk.mem_edgeSet]
      simp [diamondFourCycleWalk])

private theorem diamondChordEar_adjoin_eq_top : diamondChordEar.adjoin = ⊤ := by
  refine eq_top_iff.mpr ⟨fun x hx ↦ ?_, fun x y hxy ↦ ?_⟩
  · clear hx
    rw [Ear.verts_adjoin, diamondChordEar, Ear.toSubgraph_open]
    simp only [Set.mem_union, Walk.mem_verts_toSubgraph, diamondFourCycleWalk, Adj.toWalk,
      Walk.support_cons, Walk.support_nil]
    revert x
    decide
  · have hxy' : x ≠ y ∧ s(x, y) ≠ s(1, 3) := by simpa [diamond, deleteEdges_adj] using hxy
    clear hxy
    rw [Ear.adj_adjoin, diamondChordEar, Ear.toSubgraph_open]
    simp only [Walk.adj_toSubgraph_iff_mem_edges, diamondFourCycleWalk, Adj.toWalk,
      Walk.edges_cons, Walk.edges_nil]
    revert x y
    decide

/-- An open ear decomposition of `diamond` starting from the spanning four-cycle
`0 - 1 - 2 - 3 - 0` and adjoining the chord `0 - 2`. -/
def diamondFourCycleEarDecomposition : diamond.EarDecomposition ⊤ :=
  ((EarDecomposition.cycle diamondFourCycleWalk isCycle_diamondFourCycleWalk).snoc
    diamondChordEar).copy diamondChordEar_adjoin_eq_top

/-- `diamondFourCycleEarDecomposition` adds a single ear to the four-cycle. -/
@[simp]
theorem length_diamondFourCycleEarDecomposition : diamondFourCycleEarDecomposition.length = 1 := by
  simp [diamondFourCycleEarDecomposition]

/-- `diamondFourCycleEarDecomposition` starts at the outer four-cycle. -/
theorem initial_diamondFourCycleEarDecomposition :
    diamondFourCycleEarDecomposition.initial = diamondFourCycleWalk.toSubgraph := by
  simp [diamondFourCycleEarDecomposition]

/-- `diamondFourCycleEarDecomposition` is an open ear decomposition. -/
theorem isOpen_diamondFourCycleEarDecomposition : diamondFourCycleEarDecomposition.IsOpen := by
  rw [diamondFourCycleEarDecomposition, EarDecomposition.isOpen_copy, EarDecomposition.isOpen_snoc]
  exact ⟨EarDecomposition.isOpen_cycle _ _, by rw [diamondChordEar, Ear.kind_open]⟩

/-- The triangle `0 - 1 - 2 - 0` in `diamond`. -/
def diamondTriangleWalk : diamond.Walk 0 0 :=
  Walk.cons diamond_adj_01
    (Walk.cons diamond_adj_12
      (Walk.cons diamond_adj_20 .nil))

/-- `diamondTriangleWalk` is a cycle. -/
theorem isCycle_diamondTriangleWalk : diamondTriangleWalk.IsCycle := by
  rw [diamondTriangleWalk, Walk.cons_isCycle_iff]
  exact ⟨by simp [Walk.cons_isPath_iff], by simp⟩

/-- The two-edge path `0 - 3 - 2` in `diamond`. -/
def diamondDetourWalk : diamond.Walk 0 2 :=
  Walk.cons diamond_adj_03 (Walk.cons diamond_adj_32 .nil)

/-- `diamondDetourWalk` is a path. -/
theorem isPath_diamondDetourWalk : diamondDetourWalk.IsPath := by
  simp [diamondDetourWalk, Walk.cons_isPath_iff]

/-- The open ear `0 - 3 - 2` over the triangle `0 - 1 - 2 - 0`. -/
def diamondDetourEar : diamond.Ear diamondTriangleWalk.toSubgraph :=
  Ear.«open» diamondDetourWalk isPath_diamondDetourWalk
    (by simp [diamondTriangleWalk]) (by simp [diamondTriangleWalk]) (by decide)
    (fun w hw h0 h2 ↦ by
      simp only [diamondDetourWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact (h0 rfl).elim
      · simp [diamondTriangleWalk]
      · exact (h2 rfl).elim)
    (fun e he ↦ by
      simp only [diamondDetourWalk, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rw [Walk.edgeSet_toSubgraph, Walk.mem_edgeSet]
      rcases he with rfl | rfl <;> simp [diamondTriangleWalk])

private theorem diamondDetourEar_adjoin_eq_top : diamondDetourEar.adjoin = ⊤ := by
  refine eq_top_iff.mpr ⟨fun x hx ↦ ?_, fun x y hxy ↦ ?_⟩
  · clear hx
    rw [Ear.verts_adjoin, diamondDetourEar, Ear.toSubgraph_open]
    simp only [Set.mem_union, Walk.mem_verts_toSubgraph, diamondTriangleWalk, diamondDetourWalk,
      Walk.support_cons, Walk.support_nil]
    revert x
    decide
  · have hxy' : x ≠ y ∧ s(x, y) ≠ s(1, 3) := by simpa [diamond, deleteEdges_adj] using hxy
    clear hxy
    rw [Ear.adj_adjoin, diamondDetourEar, Ear.toSubgraph_open]
    simp only [Walk.adj_toSubgraph_iff_mem_edges, diamondTriangleWalk, diamondDetourWalk,
      Walk.edges_cons, Walk.edges_nil]
    revert x y
    decide

/-- An open ear decomposition of `diamond` starting from the triangle `0 - 1 - 2 - 0` and
adjoining the open ear `0 - 3 - 2`. -/
def diamondTriangleEarDecomposition : diamond.EarDecomposition ⊤ :=
  ((EarDecomposition.cycle diamondTriangleWalk isCycle_diamondTriangleWalk).snoc
    diamondDetourEar).copy diamondDetourEar_adjoin_eq_top

/-- `diamondTriangleEarDecomposition` adds a single ear to the triangle. -/
@[simp]
theorem length_diamondTriangleEarDecomposition : diamondTriangleEarDecomposition.length = 1 := by
  simp [diamondTriangleEarDecomposition]

/-- `diamondTriangleEarDecomposition` starts at the triangle `0 - 1 - 2 - 0`. -/
theorem initial_diamondTriangleEarDecomposition :
    diamondTriangleEarDecomposition.initial = diamondTriangleWalk.toSubgraph := by
  simp [diamondTriangleEarDecomposition]

/-- `diamondTriangleEarDecomposition` is an open ear decomposition. -/
theorem isOpen_diamondTriangleEarDecomposition : diamondTriangleEarDecomposition.IsOpen := by
  rw [diamondTriangleEarDecomposition, EarDecomposition.isOpen_copy, EarDecomposition.isOpen_snoc]
  exact ⟨EarDecomposition.isOpen_cycle _ _, by rw [diamondDetourEar, Ear.kind_open]⟩

-- On the diamond graph (`K₄` minus `{1, 3}`), the two explicit open ear decompositions of `⊤` have
-- length `1` and distinct initial subgraphs, and certify `2`-vertex-connectivity,
-- `2`-edge-connectivity, and an open ear decomposition whose initial cycle contains `{0, 2}`.
example :
    ∃ d₁ d₂ : diamond.EarDecomposition ⊤,
      d₁.IsOpen ∧ d₂.IsOpen ∧ d₁.length = 1 ∧ d₂.length = 1 ∧
        d₁.initial ≠ d₂.initial ∧ diamond.IsVertexConnected 2 ∧ diamond.IsEdgeConnected 2 ∧
        ∃ d₃ : diamond.EarDecomposition ⊤, d₃.IsOpen ∧ d₃.initial.Adj 0 2 := by
  have hne :
      diamondFourCycleEarDecomposition.initial ≠ diamondTriangleEarDecomposition.initial := by
    intro h
    have h3 : (3 : Fin 4) ∈ diamondFourCycleEarDecomposition.initial.verts := by
      simp [initial_diamondFourCycleEarDecomposition, diamondFourCycleWalk]
    rw [h] at h3
    simp [initial_diamondTriangleEarDecomposition, diamondTriangleWalk] at h3
  have hG2 : diamond.IsVertexConnected 2 :=
    isOpen_diamondFourCycleEarDecomposition.isVertexConnected_two
  exact ⟨diamondFourCycleEarDecomposition, diamondTriangleEarDecomposition,
    isOpen_diamondFourCycleEarDecomposition, isOpen_diamondTriangleEarDecomposition,
    length_diamondFourCycleEarDecomposition, length_diamondTriangleEarDecomposition, hne, hG2,
    diamondFourCycleEarDecomposition.isEdgeConnected_two,
    diamond_adj_02.exists_isOpen_earDecomposition_adj_initial hG2⟩

end TauCeti.Examples.DiamondEar
