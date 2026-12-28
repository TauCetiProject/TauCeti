/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Chordal.Elimination.Tree
public import TauCeti.LinearAlgebra.Matrix.Fill
public import TauCeti.LinearAlgebra.Matrix.LU
import TauCeti.Combinatorics.SimpleGraph.Chordal.Elimination.Reorder
import TauCeti.LinearAlgebra.Matrix.Cholesky.Equiv
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Reordering a matrix along its elimination tree

Renumbering the rows and columns of a sparse matrix `A` by a permutation `σ` usually changes the
fill of its factorization. It does not when `σ` is a *topological ordering* of the elimination
tree of `Matrix.matrixGraph A`, that is when every index is still numbered before its parent, for
instance a postordering of the tree. Then the factors of the reordered matrix
`Matrix.reindex σ σ A` are the reordered factors of `A`: they have the reordered pattern, and in
particular the same number of nonzero entries. Sparse direct solvers use this freedom, typically
with a postordering, to renumber the matrix without changing the fill.

The reason is that a topological numbering keeps the order of the endpoints of every edge of the
filled graph (`SimpleGraph.forall_isEtreeParent_lt_iff`, a consequence of Liu's theorem), while
every nonzero entry off the diagonal of a factor is such an edge (`Matrix.IsLU.adj_filledGraph`,
`TauCeti.cholesky_ne_zero_adj_filledGraph`). So the reordered factors are still triangular: they
factor the reordered matrix, and by uniqueness the reordered Cholesky factor is its Cholesky
factor. The graph-level statement, that the filled graph
and the elimination tree of the reordered graph are the reordered ones, is
`SimpleGraph.filledGraph_map_of_isTopological`.

For a positive definite matrix `A`, take `B := A.reindex σ` in the Cholesky results below.
Then `PosDefMatrix.coe_reindex` supplies the reindexing hypothesis.

Some condition on `σ` is needed: a positive definite matrix whose graph is the path `0 – 1 – 2`
has a Cholesky factor without fill, and exchanging `0` and `1` turns its graph into the star with
centre `0`. If the entries off the diagonal are negative, the Cholesky factor of the reordered
matrix has a nonzero entry `(2, 1)`, the fill edge `{1, 2}` of the star.

## Main results

* `Matrix.filledGraph_matrixGraph_submatrix_of_isTopological`: for a topological ordering `σ` of
  the elimination tree, the filled graph of the reordered matrix is the relabelled filled graph.
* `Matrix.IsLU.reindex_of_isTopological`: over an integral domain, if the proper leading principal
  minors of `A` are nonzero and `A = L * U`, then reordering `A`, `L` and `U` by a topological
  ordering of the elimination tree gives an LU factorization of the reordered matrix.
* `TauCeti.cholesky_reindex_of_isTopological`: the Cholesky factor of the reordered positive
  definite matrix is the reordered Cholesky factor.
* `TauCeti.card_cholesky_ne_zero_reindex_of_isTopological`: the two Cholesky factors have the same
  number of nonzero entries.

## References

* T. A. Davis, S. Rajamanickam and W. M. Sid-Lakhdar, *A survey of direct methods for sparse
  linear systems*, Acta Numerica 25 (2016), 383–566, Section 4.1, p. 398.
* J. W. H. Liu, *The role of elimination trees in sparse factorization*, SIAM J. Matrix Anal.
  Appl. 11 (1990), 134–172.
-/

public section

open scoped Matrix

namespace Matrix

variable {n : ℕ} {K : Type*}

/-- **Equivalent reorderings of a sparse matrix.** Let `σ` number every vertex of the elimination
tree of the graph of a square matrix `A` before its parent. Then the filled graph of the reordered
matrix `A.submatrix σ.symm σ.symm` is the filled graph of `A` relabelled by `σ`. -/
theorem filledGraph_matrixGraph_submatrix_of_isTopological {R : Type*} [Zero R]
    (A : Matrix (Fin n) (Fin n) R) {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i j, (Matrix.matrixGraph A).IsEtreeParent j i → σ j < σ i) :
    (Matrix.matrixGraph (A.submatrix σ.symm σ.symm)).filledGraph =
      (Matrix.matrixGraph A).filledGraph.map σ.toEmbedding := by
  rw [Matrix.matrixGraph_submatrix_symm]
  exact (SimpleGraph.filledGraph_map_of_isTopological _ σ.toEmbedding hσ).1

/-- **LU factors of a topological reordering.** Over an integral domain, let the proper leading
principal minors of `A` be nonzero and `A = L * U` be an LU factorization. If the permutation `σ`
numbers every vertex of the elimination tree of `matrixGraph A` before its parent, then
reordering the rows and columns of `A`, `L` and `U` by `σ` gives an LU factorization of the
reordered matrix. -/
theorem IsLU.reindex_of_isTopological [CommRing K] [IsDomain K] {A L U : Matrix (Fin n) (Fin n) K}
    (h : IsLU A L U) (hA : ∀ k (hk : k < n), (A.leadingBlock k hk.le).det ≠ 0)
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ i j, (matrixGraph A).IsEtreeParent j i → σ j < σ i) :
    IsLU (reindex σ σ A) (reindex σ σ L) (reindex σ σ U) := by
  -- `σ` keeps the order of the endpoints of every edge of the filled graph
  have hedge := SimpleGraph.forall_isEtreeParent_lt_iff.1 hσ
  refine ⟨h.isLowerTriangular.reindex_of_forall_lt fun i j hji hL ↦ ?_, fun i ↦ ?_,
    h.isUpperTriangular.reindex_of_forall_lt fun i j hij hU ↦ ?_, ?_⟩
  · exact hedge j i hji (h.adj_filledGraph hA hji (.inl hL)).symm
  · simp [h.left_apply_self]
  · exact hedge i j hij (h.adj_filledGraph hA hij (.inr hU)).symm
  · rw [reindex_apply, reindex_apply, submatrix_mul_equiv, h.mul_eq, reindex_apply]

end Matrix

namespace TauCeti

variable {n : ℕ}

/-- **The Cholesky factor of a topological reordering.** Let `B` be the positive definite real
matrix `A` with its rows and columns renumbered by a permutation `σ`. If `σ` numbers every vertex
of the elimination tree of `matrixGraph A` before its parent, then the Cholesky factor of `B` is
the Cholesky factor of `A` renumbered by `σ`. In particular the Cholesky factor of `B` has a
nonzero entry `(σ i, σ j)` exactly when that of `A` has a nonzero entry `(i, j)`. -/
theorem cholesky_reindex_of_isTopological (A B : PosDefMatrix n) (σ : Equiv.Perm (Fin n))
    (hB : (B.val : Matrix (Fin n) (Fin n) ℝ) = Matrix.reindex σ σ A.val)
    (hσ : ∀ i j, (Matrix.matrixGraph (A.val : Matrix (Fin n) (Fin n) ℝ)).IsEtreeParent j i →
      σ j < σ i) :
    (cholesky B).val = Matrix.reindex σ σ (cholesky A).val := by
  -- `σ` keeps the order of the endpoints of every edge of the filled graph
  have hedge := SimpleGraph.forall_isEtreeParent_lt_iff.1 hσ
  -- the reordered Cholesky factor of `A` is lower triangular with positive diagonal
  have hlower : (Matrix.reindex σ σ (cholesky A).val).IsLowerTriangular :=
    (cholesky A).property.1.reindex_of_forall_lt fun i j hji hL ↦
      hedge j i hji (cholesky_ne_zero_adj_filledGraph A hji hL).symm
  have hdiag (i : Fin n) : 0 < Matrix.reindex σ σ (cholesky A).val i i :=
    (cholesky A).property.2 (σ.symm i)
  -- and it is a Gram factor of `B`, so it is the Cholesky factor of `B`
  have hL : Matrix.reindex σ σ (cholesky A).val * (Matrix.reindex σ σ (cholesky A).val)ᵀ =
      (B.val : Matrix (Fin n) (Fin n) ℝ) := by
    rw [hB, Matrix.transpose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv, cholesky_mul_transpose, Matrix.reindex_apply]
  exact congrArg Subtype.val (eq_cholesky_of_mul_transpose_self_eq B ⟨_, hlower, hdiag⟩ hL).symm

/-- **Fill counts of a topological reordering.** Let `B` be the positive definite real matrix `A`
with its rows and columns renumbered by a permutation `σ` that numbers every vertex of the
elimination tree of `matrixGraph A` before its parent. Then the Cholesky factors of `A` and `B`
have the same number of nonzero entries. -/
theorem card_cholesky_ne_zero_reindex_of_isTopological (A B : PosDefMatrix n)
    (σ : Equiv.Perm (Fin n))
    (hB : (B.val : Matrix (Fin n) (Fin n) ℝ) = Matrix.reindex σ σ A.val)
    (hσ : ∀ i j, (Matrix.matrixGraph (A.val : Matrix (Fin n) (Fin n) ℝ)).IsEtreeParent j i →
      σ j < σ i) :
    Fintype.card {p : Fin n × Fin n // (cholesky B).val p.1 p.2 ≠ 0} =
      Fintype.card {p : Fin n × Fin n // (cholesky A).val p.1 p.2 ≠ 0} := by
  rw [cholesky_reindex_of_isTopological A B σ hB hσ]
  -- the entry `(σ i, σ j)` of the reordered factor is the entry `(i, j)` of the factor
  exact Fintype.card_congr ((σ.prodCongr σ).symm.subtypeEquiv fun p ↦ by simp)

end TauCeti
