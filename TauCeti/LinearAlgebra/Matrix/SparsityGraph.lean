/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The graph of a square matrix

The sparsity pattern of a square matrix `A` with index type `ι` is recorded by the simple graph
`Matrix.matrixGraph A` on `ι`, in which distinct indices `i` and `j` are adjacent when `A i j ≠ 0`
or `A j i ≠ 0`. Symmetric elimination on `A` is modelled by elimination on this graph; see
`SimpleGraph.filledGraph`.

## Main definitions

* `Matrix.matrixGraph A`: the graph of the off-diagonal nonzero entries of `A`.

## Main results

* `Matrix.matrixGraph_adj`: the adjacency of the graph of a matrix.
* `Matrix.matrixGraph_le_iff`: the graph of a matrix lies in `G` exactly when the matrix vanishes
  off the edges of `G`.
* `Matrix.matrixGraph_transpose`: a matrix and its transpose have the same graph.
* `Matrix.matrixGraph_map`: an injective zero-preserving map of the entries keeps the graph.
* `Matrix.matrixGraph_submatrix`: a principal submatrix has the induced sparsity graph.
* `Matrix.matrixGraph_submatrix_symm`: relabelling rows and columns by the same bijection relabels
  the graph.

## References

* T. A. Davis, S. Rajamanickam and W. M. Sid-Lakhdar, *A survey of direct methods for sparse
  linear systems*, Acta Numerica 25 (2016), 383–566, Section 4, p. 395.
-/

public section

namespace Matrix

variable {ι R : Type*} [Zero R]

/-- The **graph of a square matrix**: distinct indices `i` and `j` are adjacent when
`A i j ≠ 0` or `A j i ≠ 0`. -/
def matrixGraph (A : Matrix ι ι R) : SimpleGraph ι :=
  SimpleGraph.fromRel fun i j ↦ A i j ≠ 0

/-- The graph of a matrix is the graph of the relation `A i j ≠ 0`. -/
theorem matrixGraph_def (A : Matrix ι ι R) :
    matrixGraph A = SimpleGraph.fromRel fun i j ↦ A i j ≠ 0 :=
  (rfl)

/-- Distinct indices `i` and `j` are adjacent in the graph of `A` when `A i j ≠ 0` or
`A j i ≠ 0`. -/
@[simp]
theorem matrixGraph_adj {A : Matrix ι ι R} {i j : ι} :
    (matrixGraph A).Adj i j ↔ i ≠ j ∧ (A i j ≠ 0 ∨ A j i ≠ 0) :=
  SimpleGraph.fromRel_adj _ i j

/-- The graph of a matrix lies in a graph `G` exactly when the matrix vanishes off the edges
of `G`. -/
theorem matrixGraph_le_iff {A : Matrix ι ι R} {G : SimpleGraph ι} :
    matrixGraph A ≤ G ↔ ∀ i j, i ≠ j → ¬G.Adj i j → A i j = 0 := by
  refine ⟨fun h i j hij hG ↦ ?_, fun h i j hA ↦ ?_⟩
  · by_contra hA
    exact hG (h (matrixGraph_adj.2 ⟨hij, Or.inl hA⟩))
  · obtain ⟨hij, hA⟩ := matrixGraph_adj.1 hA
    by_contra hG
    rcases hA with hA | hA
    · exact hA (h i j hij hG)
    · exact hA (h j i hij.symm fun h' ↦ hG h'.symm)

/-- A matrix and its transpose have the same graph. -/
@[simp]
theorem matrixGraph_transpose (A : Matrix ι ι R) : matrixGraph Aᵀ = matrixGraph A := by
  ext i j
  simp only [matrixGraph_adj, transpose_apply]
  tauto

/-- An injective zero-preserving map of the entries does not change the graph of a matrix. -/
@[simp]
theorem matrixGraph_map {S F : Type*} [Zero S] [FunLike F R S] [ZeroHomClass F R S] {f : F}
    (hf : Function.Injective f) (A : Matrix ι ι R) : matrixGraph (A.map f) = matrixGraph A := by
  ext i j
  simp only [matrixGraph_adj, map_apply, map_ne_zero_iff f hf]

/-- The graph of a principal submatrix is the pullback of the graph along the index embedding. -/
theorem matrixGraph_submatrix {κ : Type*} (A : Matrix ι ι R) (f : κ ↪ ι) :
    matrixGraph (A.submatrix f f) = (matrixGraph A).comap f := by
  ext i j
  simp only [SimpleGraph.comap_adj, matrixGraph_adj, submatrix_apply, ne_eq, f.injective.eq_iff]

/-- Relabelling the rows and the columns of a matrix by the same bijection `e` relabels its
graph: `A.submatrix e.symm e.symm` has the entry `A i j` at `(e i, e j)`. -/
theorem matrixGraph_submatrix_symm {κ : Type*} (A : Matrix ι ι R) (e : ι ≃ κ) :
    matrixGraph (A.submatrix e.symm e.symm) = (matrixGraph A).map e.toEmbedding :=
  (matrixGraph_submatrix A e.symm.toEmbedding).trans (SimpleGraph.comap_symm _ e)

end Matrix
