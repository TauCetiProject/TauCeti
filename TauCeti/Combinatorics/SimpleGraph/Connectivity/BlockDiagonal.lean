/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Matrix.Block

import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Matrices supported on connected components

A matrix indexed by the vertices of a graph `G` whose entries vanish between distinct connected
components becomes block diagonal once the vertices are regrouped by component along Mathlib's
`SimpleGraph.verticesEquivSigmaConnectedComponent`: its diagonal blocks are its restrictions to
the supports of the components. This is the instance of
`Matrix.reindex_blockDiagonal'_toSquareBlock` for the fibres of
`SimpleGraph.connectedComponentMk`.

## Main results

* `SimpleGraph.submatrix_verticesEquivSigmaConnectedComponent_symm_eq_blockDiagonal'`: a matrix
  vanishing between distinct components is `Matrix.blockDiagonal'` of its restrictions to the
  components.
-/

public section

namespace SimpleGraph

variable {V α : Type*} (G : SimpleGraph V) [DecidableEq G.ConnectedComponent] [Zero α]

/-- A matrix whose entries vanish between distinct connected components of `G` is, after
regrouping the vertices by component, the block-diagonal matrix of its restrictions to the
components. -/
theorem submatrix_verticesEquivSigmaConnectedComponent_symm_eq_blockDiagonal'
    (M : Matrix V V α)
    (hM : ∀ i j, G.connectedComponentMk i ≠ G.connectedComponentMk j → M i j = 0) :
    M.submatrix G.verticesEquivSigmaConnectedComponent.symm
        G.verticesEquivSigmaConnectedComponent.symm =
      Matrix.blockDiagonal' fun C : G.ConnectedComponent ↦
        M.submatrix (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val) := by
  have hblock := congrArg (fun N ↦ N.submatrix (Equiv.sigmaFiberEquiv G.connectedComponentMk)
    (Equiv.sigmaFiberEquiv G.connectedComponentMk)) (M.reindex_blockDiagonal'_toSquareBlock hM)
  simp only [Matrix.reindex_apply, Matrix.submatrix_submatrix, Equiv.symm_comp_self,
    Matrix.submatrix_id_id] at hblock
  -- Mathlib defines `G.verticesEquivSigmaConnectedComponent` as the inverse of
  -- `Equiv.sigmaFiberEquiv G.connectedComponentMk`, and the fibre
  -- `{x // G.connectedComponentMk x = C}` indexing `M.toSquareBlock _ C` is `C.supp` by
  -- definition (`SimpleGraph.ConnectedComponent.mem_supp_iff` is `Iff.rfl`).
  exact hblock.symm

end SimpleGraph
