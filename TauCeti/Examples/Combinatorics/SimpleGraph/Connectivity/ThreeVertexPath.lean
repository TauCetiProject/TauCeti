/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.TwoBlocks

import Mathlib.Tactic.FinCases

/-!
# The block--cut graph of the three-vertex path

This file computes the blocks, cut vertices, and block--cut graph of the path `0 -- 1 -- 2`.
Its blocks are the vertex sets `{0, 1}` and `{1, 2}`, its only cut vertex is `1`, and its
block--cut graph is again a three-vertex path, with the cut vertex between the two block vertices.

The classification proofs specialize `TauCeti.PathCycleExamples.path_isBlock_iff`'s proof model
and `TauCeti.Examples.TrianglesSharingVertexBlockCut.isCutVertex_iff`'s block-incidence argument.
-/

public section

open Set

namespace TauCeti.Examples.ThreeVertexPathBlockCut

open SimpleGraph

/-- The three-vertex path whose blocks and block--cut graph are computed in this file. -/
abbrev graph : SimpleGraph (Fin 3) := pathGraph 3

/-- The left edge of the three-vertex path, viewed as a vertex set. -/
abbrev leftEdge : Set (Fin 3) := {0, 1}

/-- The right edge of the three-vertex path, viewed as a vertex set. -/
abbrev rightEdge : Set (Fin 3) := {1, 2}

/-- The left edge is a block of the three-vertex path. -/
theorem isBlock_leftEdge : graph.IsBlock leftEdge :=
  (isAcyclic_pathGraph 3).isBlock_pair (by simp [pathGraph_adj])

/-- The right edge is a block of the three-vertex path. -/
theorem isBlock_rightEdge : graph.IsBlock rightEdge :=
  (isAcyclic_pathGraph 3).isBlock_pair (by simp [pathGraph_adj])

/-- The two edge blocks of the three-vertex path are distinct. -/
theorem leftEdge_ne_rightEdge : leftEdge ≠ rightEdge := by
  intro h
  have hzero : (0 : Fin 3) ∈ rightEdge := h ▸ (by simp : (0 : Fin 3) ∈ leftEdge)
  simp at hzero

/-- The blocks of the three-vertex path are exactly the vertex sets `{0, 1}` and `{1, 2}`. -/
theorem isBlock_iff {B : Set (Fin 3)} :
    graph.IsBlock B ↔ B = leftEdge ∨ B = rightEdge := by
  constructor
  · intro hB
    obtain ⟨i, rfl⟩ := TauCeti.pathGraph_isBlock_iff_exists_eq_pair.mp hB
    fin_cases i <;> simp [leftEdge, rightEdge]
  · rintro (rfl | rfl)
    · exact TauCeti.pathGraph_isBlock_iff_exists_eq_pair.mpr ⟨0, by simp [leftEdge]⟩
    · exact TauCeti.pathGraph_isBlock_iff_exists_eq_pair.mpr ⟨1, by simp [rightEdge]⟩

/-- The middle vertex `1` is the unique cut vertex of the three-vertex path. -/
@[simp]
theorem isCutVertex_iff {v : Fin 3} : graph.IsCutVertex v ↔ v = 1 := by
  rw [TauCeti.isCutVertex_iff_mem_both_of_forall_isBlock_eq
    leftEdge rightEdge isBlock_leftEdge isBlock_rightEdge leftEdge_ne_rightEdge
    (fun {_} hB ↦ isBlock_iff.mp hB)]
  fin_cases v <;> simp [leftEdge, rightEdge]

/-! ## The block--cut graph -/

/-- The left edge, as a block vertex of the block--cut graph. -/
def leftBlock : graph.BlockVertex := ⟨leftEdge, isBlock_leftEdge⟩

/-- The right edge, as a block vertex of the block--cut graph. -/
def rightBlock : graph.BlockVertex := ⟨rightEdge, isBlock_rightEdge⟩

/-- The middle vertex, as a cut vertex of the block--cut graph. -/
def middleCutVertex : graph.CutVertex := ⟨1, isCutVertex_iff.mpr rfl⟩

@[simp]
theorem coe_leftBlock : (leftBlock : Set (Fin 3)) = leftEdge :=
  by simp [leftBlock]

@[simp]
theorem coe_rightBlock : (rightBlock : Set (Fin 3)) = rightEdge :=
  by simp [rightBlock]

@[simp]
theorem coe_middleCutVertex : (middleCutVertex : Fin 3) = 1 :=
  by simp [middleCutVertex]

/-- The block--cut graph of the three-vertex path is the path
`leftBlock -- middleCutVertex -- rightBlock`. -/
noncomputable def pathGraphIsoBlockCutGraph : pathGraph 3 ≃g graph.blockCutGraph :=
  TauCeti.pathGraphThreeIsoBlockCutGraph leftBlock rightBlock middleCutVertex
    (fun {_} hB ↦ isBlock_iff.mp hB)

@[simp]
theorem pathGraphIsoBlockCutGraph_apply_zero : pathGraphIsoBlockCutGraph 0 = .inl leftBlock := by
  exact TauCeti.pathGraphThreeIsoBlockCutGraph_apply_zero _ _ _ _

@[simp]
theorem pathGraphIsoBlockCutGraph_apply_one :
    pathGraphIsoBlockCutGraph 1 = .inr middleCutVertex := by
  exact TauCeti.pathGraphThreeIsoBlockCutGraph_apply_one _ _ _ _

@[simp]
theorem pathGraphIsoBlockCutGraph_apply_two : pathGraphIsoBlockCutGraph 2 = .inl rightBlock := by
  exact TauCeti.pathGraphThreeIsoBlockCutGraph_apply_two _ _ _ _

/-- The block--cut graph of the three-vertex path is a tree. -/
theorem blockCutGraph_isTree : graph.blockCutGraph.IsTree :=
  pathGraphIsoBlockCutGraph.isTree_iff.mp (isTree_pathGraph_add_one 2)

end TauCeti.Examples.ThreeVertexPathBlockCut
