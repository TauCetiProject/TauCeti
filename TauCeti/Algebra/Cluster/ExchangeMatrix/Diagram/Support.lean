/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.CartanCompanion
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Diagram
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Matrix.Block

import TauCeti.Algebra.Cluster.ExchangeMatrix.Symmetrizer
import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockDiagonal

/-!
# The diagram graph of a skew-symmetrizable matrix

For a skew-symmetrizable integer matrix `B`, the diagram graph `diagramGraph B.cartanCompanion`
joins distinct `i` and `j` precisely when `B i j ≠ 0`: it is the support graph of `B`.
Consequently every entry of `B` between vertices in distinct connected components vanishes, so
regrouping the vertices by component puts `B` into block-diagonal form with connected blocks.

## Main results

* `Matrix.IsSkewSymmetrizer.diagramGraph_cartanCompanion_adj_iff`: adjacency in
  `diagramGraph B.cartanCompanion` is `B i j ≠ 0`.
* `Matrix.IsSkewSymmetrizer.diagramGraph_cartanCompanion_eq_fromRel`:
  `diagramGraph B.cartanCompanion = SimpleGraph.fromRel (fun i j ↦ B i j ≠ 0)`.
* `Matrix.IsSkewSymmetrizer.apply_eq_zero_of_not_reachable` and
  `Matrix.IsSkewSymmetrizer.apply_eq_zero_of_connectedComponentMk_ne`: entries between distinct
  connected components vanish.
* `Matrix.IsSkewSymmetrizer.submatrix_verticesEquivSigmaConnectedComponent_symm_eq_blockDiagonal'`:
  `B` is simultaneously permutation-equivalent to `Matrix.blockDiagonal'` of its connected
  component blocks.
* `TauCeti.connected_diagramGraph_cartanCompanion_component`: each of those blocks has a connected
  diagram.
-/

public section

open TauCeti

namespace Matrix.IsSkewSymmetrizer

variable {K : Type*} [DecidableEq K] {B : Matrix K K ℤ} {s : K → ℤ}

/-- Vertices are adjacent in `diagramGraph B.cartanCompanion` iff `B i j ≠ 0`. -/
theorem diagramGraph_cartanCompanion_adj_iff (h : B.IsSkewSymmetrizer s) {i j : K} :
    (diagramGraph B.cartanCompanion).Adj i j ↔ B i j ≠ 0 := by
  rw [diagramGraph_adj]
  refine ⟨fun ⟨hij, hB, _⟩ ↦ ?_, fun hB ↦ ?_⟩
  · simpa [cartanCompanion_apply_of_ne _ hij] using hB
  · have hij : i ≠ j := fun hij ↦ hB (hij ▸ h.apply_self i)
    have hB' : B j i ≠ 0 := (h.apply_eq_zero_iff (i := i) (j := j)).not.mp hB
    simp [cartanCompanion_apply_of_ne _ (Ne.symm hij), hij, hB, hB']

/-- The diagram graph of `B.cartanCompanion` is the nonzero-entry graph of `B`. -/
theorem diagramGraph_cartanCompanion_eq_fromRel (h : B.IsSkewSymmetrizer s) :
    diagramGraph B.cartanCompanion = SimpleGraph.fromRel (fun i j ↦ B i j ≠ 0) := by
  ext i j
  rw [h.diagramGraph_cartanCompanion_adj_iff, h.fromRel_adj_iff]

/-- Entries of `B` between vertices that are not joined in `diagramGraph B.cartanCompanion`
vanish. -/
theorem apply_eq_zero_of_not_reachable (h : B.IsSkewSymmetrizer s) {i j : K}
    (hnot : ¬(diagramGraph B.cartanCompanion).Reachable i j) : B i j = 0 :=
  by_contra fun hne ↦ hnot (h.diagramGraph_cartanCompanion_adj_iff.mpr hne).reachable

/-- Entries of `B` between distinct connected components of `diagramGraph B.cartanCompanion`
vanish. -/
theorem apply_eq_zero_of_connectedComponentMk_ne (h : B.IsSkewSymmetrizer s) {i j : K}
    (hij : (diagramGraph B.cartanCompanion).connectedComponentMk i ≠
      (diagramGraph B.cartanCompanion).connectedComponentMk j) : B i j = 0 :=
  h.apply_eq_zero_of_not_reachable fun hr ↦ hij (SimpleGraph.ConnectedComponent.sound hr)

/-- Partitioning `K` along `SimpleGraph.verticesEquivSigmaConnectedComponent` puts `B` into
block-diagonal form `Matrix.blockDiagonal'` with connected blocks. -/
theorem submatrix_verticesEquivSigmaConnectedComponent_symm_eq_blockDiagonal'
    [DecidableEq (diagramGraph B.cartanCompanion).ConnectedComponent]
    (h : B.IsSkewSymmetrizer s) :
    B.submatrix (diagramGraph B.cartanCompanion).verticesEquivSigmaConnectedComponent.symm
        (diagramGraph B.cartanCompanion).verticesEquivSigmaConnectedComponent.symm =
      Matrix.blockDiagonal' fun C : (diagramGraph B.cartanCompanion).ConnectedComponent ↦
        B.submatrix (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val) :=
  SimpleGraph.submatrix_verticesEquivSigmaConnectedComponent_symm_eq_blockDiagonal' _ B
    fun _ _ ↦ h.apply_eq_zero_of_connectedComponentMk_ne

end Matrix.IsSkewSymmetrizer

namespace TauCeti

variable {K : Type*} [DecidableEq K]

/-- Every connected component of `diagramGraph B.cartanCompanion` induces a connected diagram
graph on its restricted exchange matrix. -/
theorem connected_diagramGraph_cartanCompanion_component {B : Matrix K K ℤ}
    (C : (diagramGraph B.cartanCompanion).ConnectedComponent) :
    (diagramGraph
      (B.submatrix (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val)).cartanCompanion).Connected :=
  by
  rw [Matrix.cartanCompanion_submatrix _ Subtype.val_injective,
    diagramGraph_submatrix Subtype.val_injective]
  exact C.connected_toSimpleGraph

end TauCeti
