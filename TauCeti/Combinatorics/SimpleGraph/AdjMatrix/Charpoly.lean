/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Block
import TauCeti.LinearAlgebra.Matrix.Charpoly.Derivative
import TauCeti.LinearAlgebra.Matrix.Determinant.SparseRowCol

/-!
# The characteristic polynomial of a graph: vertex deletion

Write `p_G = det(t I - A)` for the characteristic polynomial of the adjacency matrix `A` of a
finite simple graph `G`, over a commutative ring. If `v` is an isolated vertex, the column of `A`
at `v` vanishes, and the characteristic polynomial factors as `t` times that of the graph
`G - v` induced on the other vertices: `p_G = t p_{G - v}`. On a single vertex this reads
`p_{K₁} = t`, the characteristic polynomial of the empty graph being `1`. If `v` is a pendant
vertex, of degree `1` with neighbour `u`, then `p_G = t p_{G - v} - p_{G - u - v}`. For every
graph, the derivative of `p_G` is the sum of the characteristic polynomials of the vertex-deleted
graphs: `p_G' = ∑_v p_{G - v}`.

## Main results

* `SimpleGraph.submatrix_charmatrix_adjMatrix`: a principal submatrix of the characteristic
  matrix of `A` is the characteristic matrix of the adjacency matrix of the induced graph.
* `SimpleGraph.charpoly_adjMatrix_of_degree_eq_zero`: if `v` has degree `0`, then
  `p_G = t p_{G - v}`.
* `SimpleGraph.charpoly_adjMatrix_of_leaf`: if `v` has degree `1` and neighbour `u`, then
  `p_G = t p_{G - v} - p_{G - u - v}`.
* `SimpleGraph.derivative_charpoly_adjMatrix`: `p_G' = ∑_v p_{G - v}`.

## References

* D. Cvetkovic, P. Rowlinson, S. Simic, *An Introduction to the Theory of Graph Spectra*,
  Cambridge University Press (2010), Section 2.3, Theorem 2.2.1, p. 30, and Theorem 2.3.1, p. 35.
* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge University Press (1993), Additional
  result 2a, p. 11.

The statement over `ℤ` and a proof through Mathlib's `Matrix.twoBlockTriangular_det` are in
lean-ASGT, `ASGT/GraphPolynomials/Characteristic.lean` (`charpoly_adjMatrix_of_degree_eq_zero`);
the proof here goes through Tau Ceti's
`Matrix.charpoly_eq_X_sub_C_mul_charpoly_toBlock`. The pendant-vertex recurrence is adapted from
`charpoly_adjMatrix_of_leaf` in the same lean-ASGT file (https://github.com/bjbraams/lean-ASGT),
stated there over `ℤ`; here it expands the determinant along the row and the column of the
pendant vertex with `Matrix.det_eq_sub_of_sparse_row_col`, over any finite vertex type.
-/

public section

open Matrix Polynomial

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **The characteristic polynomial at an isolated vertex.** If the vertex `v` has degree `0`,
the characteristic polynomial of the adjacency matrix of `G` over a commutative ring is `X` times
that of the graph induced on the other vertices. -/
theorem charpoly_adjMatrix_of_degree_eq_zero (R : Type*) [CommRing R] {v : V}
    (hv : G.degree v = 0) :
    (G.adjMatrix R).charpoly = X * ((G.induce ({v}ᶜ : Set V)).adjMatrix R).charpoly := by
  have hcol (w : V) (_ : w ≠ v) : G.adjMatrix R w v = 0 := by
    simp [adjMatrix_apply, G.adj_comm w v, (G.degree_eq_zero v).1 hv w]
  let e : {w // w ≠ v} ≃ ({v}ᶜ : Set V) :=
    Equiv.subtypeEquivRight fun _ ↦ Set.mem_compl_singleton_iff.symm
  -- The block of `A` off `v`, reindexed by `e`, is the adjacency matrix of the induced graph.
  have hblock : reindex e e ((G.adjMatrix R).toBlock (· ≠ v) (· ≠ v)) =
      (G.induce ({v}ᶜ : Set V)).adjMatrix R := by
    rw [← submatrix_adjMatrix_induce]
    ext i j
    simp [e, reindex_apply]
  rw [charpoly_eq_X_sub_C_mul_charpoly_toBlock hcol, ← charpoly_reindex e, hblock]
  simp [adjMatrix_apply]

/-- A principal submatrix of the characteristic matrix of the adjacency matrix, on the rows and
columns of a set `s` of vertices, is the characteristic matrix of the adjacency matrix of the graph
induced on `s`. -/
@[simp]
theorem submatrix_charmatrix_adjMatrix (R : Type*) [CommRing R] (s : Set V) [Fintype s]
    [DecidableEq s] [DecidableRel (G.induce s).Adj] :
    (G.adjMatrix R).charmatrix.submatrix ((↑) : s → V) (↑) =
      ((G.induce s).adjMatrix R).charmatrix := by
  rw [← charmatrix_submatrix _ Subtype.val_injective, submatrix_adjMatrix_induce]

/-- **The characteristic polynomial at a pendant vertex.** If `v` has degree `1` and neighbour
`u`, the characteristic polynomial of the adjacency matrix of `G` over a commutative ring is
`p_G = X p_{G - v} - p_{G - u - v}`, where `G - v` and `G - u - v` are the graphs induced on
`{v}ᶜ` and `{u, v}ᶜ`. -/
theorem charpoly_adjMatrix_of_leaf (R : Type*) [CommRing R] {u v : V} (huv : G.Adj u v)
    (hv : G.degree v = 1) :
    (G.adjMatrix R).charpoly =
      X * ((G.induce ({v}ᶜ : Set V)).adjMatrix R).charpoly -
        ((G.induce ({u, v}ᶜ : Set V)).adjMatrix R).charpoly := by
  -- The only neighbour of `v` is `u`.
  have hadj (x : V) (hx : x ≠ u) : ¬G.Adj v x := fun hvx ↦ by
    obtain ⟨w, -, hw⟩ := (degree_eq_one_iff_existsUnique_adj (G := G)).1 hv
    exact hx ((hw x hvx).trans (hw u huv.symm).symm)
  have hrow (x : V) (hxu : x ≠ u) (hxv : x ≠ v) : (G.adjMatrix R).charmatrix v x = 0 := by
    simp [charmatrix_apply_ne _ _ _ (Ne.symm hxv), hadj x hxu]
  have hcol (x : V) (hxu : x ≠ u) (hxv : x ≠ v) : (G.adjMatrix R).charmatrix x v = 0 := by
    simp [charmatrix_apply_ne _ _ _ hxv, G.adj_comm x v, hadj x hxu]
  -- Expand along the row and the column of `v`; both minors are characteristic matrices of
  -- induced graphs.
  rw [charpoly, det_eq_sub_of_sparse_row_col _ huv.ne hrow hcol, submatrix_charmatrix_adjMatrix,
    submatrix_charmatrix_adjMatrix, ← charpoly, ← charpoly]
  simp [charmatrix_apply_eq, charmatrix_apply_ne _ _ _ huv.ne,
    charmatrix_apply_ne _ _ _ huv.ne.symm, huv, huv.symm]

/-- **The derivative of the characteristic polynomial of a graph.** Over a commutative ring,
`p_G' = ∑_v p_{G - v}`, where `G - v` is the graph induced on `{v}ᶜ`: the principal submatrix of
the adjacency matrix off `v` is the adjacency matrix of `G - v`. -/
theorem derivative_charpoly_adjMatrix (R : Type*) [CommRing R] :
    derivative (G.adjMatrix R).charpoly =
      ∑ v, ((G.induce ({v}ᶜ : Set V)).adjMatrix R).charpoly := by
  rw [derivative_charpoly]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  let e : {w // w ≠ v} ≃ ({v}ᶜ : Set V) :=
    Equiv.subtypeEquivRight fun _ ↦ Set.mem_compl_singleton_iff.symm
  rw [← charpoly_reindex e, ← submatrix_adjMatrix_induce, reindex_apply, submatrix_submatrix]
  -- `e` changes only the membership proof, so `Subtype.val ∘ e.symm = Subtype.val`.
  rfl

end SimpleGraph
