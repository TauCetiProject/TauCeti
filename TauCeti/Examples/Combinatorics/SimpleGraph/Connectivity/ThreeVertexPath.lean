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
Its blocks are its two edges, its only cut vertex is `1`, and its block--cut graph is again a
three-vertex path, with the cut vertex between the two block vertices.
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

/-- The blocks of the three-vertex path are exactly its two edges. -/
theorem isBlock_iff {B : Set (Fin 3)} :
    graph.IsBlock B ↔ B = leftEdge ∨ B = rightEdge := by
  constructor
  · intro hB
    rcases ((isAcyclic_pathGraph 3).isBlock_iff_exists_isIsolated_or_adj.mp hB) with
      ⟨v, hv, -⟩ | ⟨v, w, hvw, rfl⟩
    · exact ((preconnected_pathGraph 3).not_isIsolated v hv).elim
    · have hleft : ({1, 0} : Set (Fin 3)) = leftEdge := pair_comm _ _
      have hright : ({2, 1} : Set (Fin 3)) = rightEdge := pair_comm _ _
      fin_cases v <;> fin_cases w <;> simp_all [pathGraph_adj]
  · rintro (rfl | rfl)
    · exact isBlock_leftEdge
    · exact isBlock_rightEdge

/-- The middle vertex `1` is the unique cut vertex of the three-vertex path. -/
theorem isCutVertex_iff {v : Fin 3} : graph.IsCutVertex v ↔ v = 1 := by
  refine SimpleGraph.isCutVertex_iff_exists_isBlock_ne.trans ⟨?_, ?_⟩
  · rintro ⟨B, C, hB, hC, hBC, hvB, hvC⟩
    rcases isBlock_iff.mp hB with rfl | rfl <;> rcases isBlock_iff.mp hC with rfl | rfl
    · exact absurd rfl hBC
    · fin_cases v <;> simp_all
    · fin_cases v <;> simp_all
    · exact absurd rfl hBC
  · rintro rfl
    exact ⟨leftEdge, rightEdge, isBlock_leftEdge, isBlock_rightEdge, leftEdge_ne_rightEdge,
      by simp, by simp⟩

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
  pathGraphThreeIsoBlockCutGraph leftBlock rightBlock middleCutVertex
    (fun h ↦ leftEdge_ne_rightEdge (congrArg Subtype.val h))
    (fun B ↦ by
      rcases isBlock_iff.mp B.property with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h))
    (fun v ↦ Subtype.ext (isCutVertex_iff.mp v.property))
    (by simp) (by simp)

@[simp]
theorem pathGraphIsoBlockCutGraph_zero : pathGraphIsoBlockCutGraph 0 = .inl leftBlock := by
  simp [pathGraphIsoBlockCutGraph]

@[simp]
theorem pathGraphIsoBlockCutGraph_one : pathGraphIsoBlockCutGraph 1 = .inr middleCutVertex := by
  simp [pathGraphIsoBlockCutGraph]

@[simp]
theorem pathGraphIsoBlockCutGraph_two : pathGraphIsoBlockCutGraph 2 = .inl rightBlock := by
  simp [pathGraphIsoBlockCutGraph]

/-- The block--cut graph of the three-vertex path is a tree. -/
theorem blockCutGraph_isTree : graph.blockCutGraph.IsTree :=
  pathGraphIsoBlockCutGraph.isTree_iff.mp (isTree_pathGraph_add_one 2)

end TauCeti.Examples.ThreeVertexPathBlockCut
