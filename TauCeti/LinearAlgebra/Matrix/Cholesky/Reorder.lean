/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Chordal.Elimination.Tree
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
public import TauCeti.LinearAlgebra.Matrix.SparsityGraph
import TauCeti.Combinatorics.SimpleGraph.Chordal.Elimination.Reorder
import TauCeti.LinearAlgebra.Matrix.Cholesky.Equiv
import TauCeti.LinearAlgebra.Matrix.Fill

/-!
# Cholesky factors under equivalent reorderings

Renumbering the unknowns of a positive definite system by a permutation `σ` replaces the matrix
`A` by `A.submatrix σ.symm σ.symm`, whose entry at `(σ i, σ j)` is `A i j`. In general this
changes the Cholesky factor and its fill. It does not when `σ` is a topological ordering of the
elimination tree of the graph of `A`, numbering every vertex before its parent, as a postordering
of the tree does: then the Cholesky factor of the reordered matrix is the reordered Cholesky factor,
and in particular the two factors have the same number of nonzero entries.

The reordered factor is lower triangular because every nonzero entry `(i, j)`, `j < i`, of the
Cholesky factor is an edge of the filled graph (`TauCeti.cholesky_ne_zero_adj_filledGraph`), and a
topological ordering keeps the order of the endpoints of every such edge
(`SimpleGraph.forall_isEtreeParent_lt_iff`). Its diagonal is positive and it is a Gram factor of
the reordered matrix, so it is the Cholesky factor by uniqueness
(`TauCeti.eq_cholesky_of_mul_transpose_self_eq`). This is the matrix form of the equivalence of
reorderings for graphs, `SimpleGraph.filledGraph_map_of_isTopological`.

## Main definitions

* `TauCeti.PosDefMatrix.reindex`: a positive definite matrix with rows and columns renumbered by a
  permutation.

## Main results

* `Matrix.filledGraph_matrixGraph_submatrix_of_isTopological`: for a topological ordering `σ` of
  the elimination tree, the filled graph of the reordered matrix is the relabelled filled graph.
* `TauCeti.cholesky_reindex_of_isTopological`: for a topological ordering `σ` of the elimination
  tree, the Cholesky factor of the reordered matrix is the reordered Cholesky factor.
* `TauCeti.card_cholesky_reindex_ne_zero_of_isTopological`: the two factors have the same number
  of nonzero entries.

## References

* T. A. Davis, S. Rajamanickam and W. M. Sid-Lakhdar, *A survey of direct methods for sparse
  linear systems*, Acta Numerica 25 (2016), 383–566, Section 4.1, p. 398.
* J. W. H. Liu, *The role of elimination trees in sparse factorization*, SIAM J. Matrix Anal.
  Appl. 11 (1990), 134–172.
-/

public section

noncomputable section

open scoped Matrix

variable {n : ℕ}

/-- **Equivalent reorderings of a sparse matrix.** Let `σ` number every vertex of the elimination
tree of the graph of a square matrix `A` before its parent. Then the filled graph of the reordered
matrix `A.submatrix σ.symm σ.symm` is the filled graph of `A` relabelled by `σ`. -/
theorem Matrix.filledGraph_matrixGraph_submatrix_of_isTopological {R : Type*} [Zero R]
    (A : Matrix (Fin n) (Fin n) R) {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i j, (Matrix.matrixGraph A).IsEtreeParent j i → σ j < σ i) :
    (Matrix.matrixGraph (A.submatrix σ.symm σ.symm)).filledGraph =
      (Matrix.matrixGraph A).filledGraph.map σ.toEmbedding := by
  rw [Matrix.matrixGraph_submatrix_symm]
  exact (SimpleGraph.filledGraph_map_of_isTopological _ σ.toEmbedding hσ).1

namespace TauCeti

/-- The positive definite matrix `A` with rows and columns renumbered by the permutation `σ`:
the matrix `A.submatrix σ.symm σ.symm`, whose entry at `(σ i, σ j)` is `A i j`. -/
def PosDefMatrix.reindex (σ : Equiv.Perm (Fin n)) (A : PosDefMatrix n) : PosDefMatrix n :=
  ⟨⟨(A.val : Matrix (Fin n) (Fin n) ℝ).submatrix σ.symm σ.symm,
      Matrix.isHermitian_iff_isSelfAdjoint.mp (A.property.isHermitian.submatrix _)⟩,
    A.property.submatrix σ.symm.injective⟩

/-- The matrix underlying `A.reindex σ` is `A.submatrix σ.symm σ.symm`. -/
@[simp]
theorem PosDefMatrix.coe_reindex (σ : Equiv.Perm (Fin n)) (A : PosDefMatrix n) :
    ((A.reindex σ).val : Matrix (Fin n) (Fin n) ℝ) =
      (A.val : Matrix (Fin n) (Fin n) ℝ).submatrix σ.symm σ.symm :=
  (rfl)

/-- **Equivalent reorderings of a Cholesky factorization.** Let `σ` number every vertex of the
elimination tree of the graph of a positive definite matrix `A` before its parent, as a
postordering of the tree does. Then the Cholesky factor of the reordered matrix
`A.submatrix σ.symm σ.symm` is the reordered Cholesky factor of `A`. -/
theorem cholesky_reindex_of_isTopological (A : PosDefMatrix n) {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i j, (Matrix.matrixGraph (A.val : Matrix (Fin n) (Fin n) ℝ)).IsEtreeParent j i →
      σ j < σ i) :
    (cholesky (A.reindex σ)).val = (cholesky A).val.submatrix σ.symm σ.symm := by
  set L := (cholesky A).val
  have hedge := SimpleGraph.forall_isEtreeParent_lt_iff.1 hσ
  -- The reordered factor is lower triangular: a nonzero entry `L a b` with `b < a` is an edge of
  -- the filled graph, so `σ b < σ a`.
  have hlow : (L.submatrix σ.symm σ.symm).IsLowerTriangular := by
    intro i j hij
    simp only [OrderDual.toDual_lt_toDual] at hij
    rw [Matrix.submatrix_apply]
    by_contra h
    rcases lt_trichotomy (σ.symm i) (σ.symm j) with hlt | heq | hgt
    · exact h ((cholesky A).property.1 hlt)
    · exact hij.ne (σ.symm.injective heq)
    · have := hedge _ _ hgt (cholesky_ne_zero_adj_filledGraph A hgt h).symm
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
      exact hij.not_gt this
  have hL' : (⟨L.submatrix σ.symm σ.symm, hlow, fun i ↦ (cholesky A).property.2 _⟩ :
      PosDiagLowerTriangular n) = cholesky (A.reindex σ) := by
    refine eq_cholesky_of_mul_transpose_self_eq _ _ ?_
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, cholesky_mul_transpose,
      PosDefMatrix.coe_reindex]
  rw [← hL']

/-- **Equal fill counts.** Under a topological ordering `σ` of the elimination tree of the graph
of a positive definite matrix `A`, the Cholesky factors of `A` and of the reordered matrix have the
same number of nonzero entries. -/
theorem card_cholesky_reindex_ne_zero_of_isTopological (A : PosDefMatrix n)
    {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i j, (Matrix.matrixGraph (A.val : Matrix (Fin n) (Fin n) ℝ)).IsEtreeParent j i →
      σ j < σ i) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ (cholesky (A.reindex σ)).val p.1 p.2 ≠ 0).card =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ (cholesky A).val p.1 p.2 ≠ 0).card := by
  refine Finset.card_equiv ((σ.prodCongr σ).symm) fun p ↦ ?_
  rw [Finset.mem_filter_univ, Finset.mem_filter_univ, cholesky_reindex_of_isTopological A hσ]
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_fst,
    Prod.map_snd]

end TauCeti
