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

The reusable APIs specialized here are `TauCeti.isBlock_pathGraph_iff_exists_eq_pair` and
`SimpleGraph.isCutVertex_iff_mem_and_mem_of_forall_isBlock_eq`. The example proofs also build on
the earlier four-vertex path and two-triangle computations in
`TauCeti.PathCycleExamples.path_isBlock_iff` and
`TauCeti.Examples.TrianglesSharingVertexBlockCut.isCutVertex_iff`.
-/

public section

open Set

namespace TauCeti.Examples.ThreeVertexPathBlockCut

open SimpleGraph

/-- The three-vertex path whose blocks and block--cut graph are computed in this file. -/
abbrev graph : SimpleGraph (Fin 3) := pathGraph 3

/-- The endpoint set of the left edge of the three-vertex path. -/
abbrev leftEndpoints : Set (Fin 3) := {0, 1}

/-- The endpoint set of the right edge of the three-vertex path. -/
abbrev rightEndpoints : Set (Fin 3) := {1, 2}

/-- The endpoint sets of the two edges of the three-vertex path are distinct. -/
theorem leftEndpoints_ne_rightEndpoints : leftEndpoints ≠ rightEndpoints := by
  intro h
  have hzero : (0 : Fin 3) ∈ rightEndpoints :=
    h ▸ (by simp : (0 : Fin 3) ∈ leftEndpoints)
  simp at hzero

/-- The blocks of the three-vertex path are exactly the vertex sets `{0, 1}` and `{1, 2}`. -/
theorem isBlock_iff {B : Set (Fin 3)} :
    graph.IsBlock B ↔ B = leftEndpoints ∨ B = rightEndpoints := by
  constructor
  · intro hB
    obtain ⟨i, rfl⟩ := TauCeti.isBlock_pathGraph_iff_exists_eq_pair.mp hB
    fin_cases i <;> simp [leftEndpoints, rightEndpoints]
  · rintro (rfl | rfl)
    · exact TauCeti.isBlock_pathGraph_iff_exists_eq_pair.mpr ⟨0, by simp [leftEndpoints]⟩
    · exact TauCeti.isBlock_pathGraph_iff_exists_eq_pair.mpr ⟨1, by simp [rightEndpoints]⟩

/-- The middle vertex `1` is the unique cut vertex of the three-vertex path. -/
@[simp]
theorem isCutVertex_iff {v : Fin 3} : graph.IsCutVertex v ↔ v = 1 := by
  rw [SimpleGraph.isCutVertex_iff_mem_and_mem_of_forall_isBlock_eq
    leftEndpoints rightEndpoints (isBlock_iff.mpr (Or.inl rfl))
    (isBlock_iff.mpr (Or.inr rfl)) leftEndpoints_ne_rightEndpoints
    (fun {_} hB ↦ isBlock_iff.mp hB)]
  fin_cases v <;> simp [leftEndpoints, rightEndpoints]

/-! ## The block--cut graph -/

/-- The incidence vertex representing the left endpoint-set block. -/
def leftBlock : graph.BlockVertex := ⟨leftEndpoints, isBlock_iff.mpr (Or.inl rfl)⟩

/-- The incidence vertex representing the right endpoint-set block. -/
def rightBlock : graph.BlockVertex := ⟨rightEndpoints, isBlock_iff.mpr (Or.inr rfl)⟩

/-- The middle vertex, as a cut vertex of the block--cut graph. -/
def middleCutVertex : graph.CutVertex := ⟨1, isCutVertex_iff.mpr rfl⟩

@[simp]
theorem coe_leftBlock : (leftBlock : Set (Fin 3)) = leftEndpoints :=
  by simp [leftBlock]

@[simp]
theorem coe_rightBlock : (rightBlock : Set (Fin 3)) = rightEndpoints :=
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

/-- The inverse block--cut isomorphism sends the left block vertex to path vertex `0`. -/
@[simp]
theorem pathGraphIsoBlockCutGraph_symm_apply_leftBlock :
    pathGraphIsoBlockCutGraph.symm (.inl leftBlock) = 0 := by
  exact TauCeti.pathGraphThreeIsoBlockCutGraph_symm_apply_inl_left _ _ _ _

/-- The inverse block--cut isomorphism sends the middle cut vertex to path vertex `1`. -/
@[simp]
theorem pathGraphIsoBlockCutGraph_symm_apply_middleCutVertex :
    pathGraphIsoBlockCutGraph.symm (.inr middleCutVertex) = 1 := by
  exact TauCeti.pathGraphThreeIsoBlockCutGraph_symm_apply_inr _ _ _ _

/-- The inverse block--cut isomorphism sends the right block vertex to path vertex `2`. -/
@[simp]
theorem pathGraphIsoBlockCutGraph_symm_apply_rightBlock :
    pathGraphIsoBlockCutGraph.symm (.inl rightBlock) = 2 := by
  exact TauCeti.pathGraphThreeIsoBlockCutGraph_symm_apply_inl_right _ _ _ _

end TauCeti.Examples.ThreeVertexPathBlockCut
