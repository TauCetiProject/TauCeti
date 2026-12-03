/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Block
import TauCeti.LinearAlgebra.Matrix.Determinant.SparseExpansion

/-!
# The characteristic polynomial of a graph at a vertex of degree zero or one

Write `p_G = det(t I - A)` for the characteristic polynomial of the adjacency matrix `A` of a
finite simple graph `G`, over a commutative ring. If `v` is an isolated vertex, the column of `A`
at `v` vanishes, and the characteristic polynomial factors as `t` times that of the graph
`G - v` induced on the other vertices: `p_G = t p_{G - v}`. On a single vertex this reads
`p_{K₁} = t`, the characteristic polynomial of the empty graph being `1`.

If `v` is a pendant vertex, of degree `1` with neighbour `u`, then the row and the column of
`t I - A` at `v` vanish outside `u` and `v`, and expanding the determinant along them gives
`p_G = t p_{G - v} - p_{G - u - v}`, where `G - u - v` is the graph induced on the vertices other
than `u` and `v`. Repeated along a pendant path, this is the recursion behind the comparison of
the largest eigenvalues of trees obtained by moving pendant paths.

## Main results

* `SimpleGraph.charpoly_adjMatrix_of_degree_eq_zero`: if `v` has degree `0`, then
  `p_G = t p_{G - v}`.
* `SimpleGraph.charpoly_adjMatrix_of_leaf`: if `v` has degree `1` and neighbour `u`, then
  `p_G = t p_{G - v} - p_{G - u - v}`.

## References

* D. Cvetkovic, P. Rowlinson, S. Simic, *An Introduction to the Theory of Graph Spectra*,
  Cambridge University Press (2010), Theorem 2.2.1 and Section 2.3.
* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge University Press (1993),
  Additional result 2a.

The statement over `ℤ` and a proof through Mathlib's `Matrix.twoBlockTriangular_det` are in
lean-ASGT, `ASGT/GraphPolynomials/Characteristic.lean` (`charpoly_adjMatrix_of_degree_eq_zero`);
the proof here goes through Tau Ceti's
`Matrix.charpoly_eq_X_sub_C_mul_charpoly_toBlock`.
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
    ext i j
    simp [e, reindex_apply, adjMatrix_apply]
  rw [charpoly_eq_X_sub_C_mul_charpoly_toBlock hcol, ← charpoly_reindex e, hblock]
  simp [adjMatrix_apply]

/-- **The characteristic polynomial at a pendant vertex.** If the vertex `v` has degree `1` and
neighbour `u`, the characteristic polynomial of the adjacency matrix of `G` over a commutative ring
is `X` times that of the graph induced on the vertices other than `v`, minus that of the graph
induced on the vertices other than `u` and `v`. -/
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
  -- A principal submatrix of `A` is the adjacency matrix of an induced graph, as the embedding
  -- `Embedding.induce s` of the induced graph is the inclusion of `s`.
  have hsub (s : Set V) [DecidableRel (G.induce s).Adj] :
      (G.adjMatrix R).submatrix ((↑) : s → V) (↑) = (G.induce s).adjMatrix R :=
    (Embedding.induce s).submatrix_adjMatrix R
  rw [charpoly, det_eq_of_row_column_eq_zero _ huv.ne hrow hcol,
    ← charmatrix_submatrix _ Subtype.val_injective, ← charmatrix_submatrix _ Subtype.val_injective,
    ← charpoly, ← charpoly, hsub, hsub,
    charmatrix_apply_eq, charmatrix_apply_ne _ _ _ huv.ne.symm, charmatrix_apply_ne _ _ _ huv.ne]
  simp [huv, huv.symm]

end SimpleGraph
