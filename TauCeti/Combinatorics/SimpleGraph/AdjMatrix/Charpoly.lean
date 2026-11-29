/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Block

/-!
# The characteristic polynomial of a graph with an isolated vertex

Write `p_G = det(t I - A)` for the characteristic polynomial of the adjacency matrix `A` of a
finite simple graph `G`, over a commutative ring. If `v` is an isolated vertex, the column of `A`
at `v` vanishes, and the characteristic polynomial factors as `t` times that of the graph
`G - v` induced on the other vertices: `p_G = t p_{G - v}`. On a single vertex this reads
`p_{K₁} = t`, the characteristic polynomial of the empty graph being `1`.

## Main results

* `SimpleGraph.charpoly_adjMatrix_of_degree_eq_zero`: if `v` has degree `0`, then
  `p_G = t p_{G - v}`.

## References

* D. Cvetkovic, P. Rowlinson, S. Simic, *An Introduction to the Theory of Graph Spectra*,
  Cambridge University Press (2010), Section 2.3.

The statement over `ℤ` and a proof through Mathlib's `Matrix.twoBlockTriangular_det` are in
lean-ASGT, `ASGT/GraphPolynomials/Characteristic.lean` (`charpoly_adjMatrix_of_degree_eq_zero`);
the proof here goes through Tau Ceti's
`Matrix.charpoly_eq_X_sub_C_mul_charpoly_toSquareBlockProp`.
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
  have hcol (w : V) (_ : w ≠ v) : G.adjMatrix R w v = 0 :=
    ite_eq_right_iff.2 fun h ↦ absurd h.symm ((G.degree_eq_zero v).1 hv w)
  rw [charpoly_eq_X_sub_C_mul_charpoly_toSquareBlockProp hcol,
    ← charpoly_reindex (Equiv.subtypeEquivRight fun _ ↦ Set.mem_compl_singleton_iff.symm)]
  -- The reindexed block of `A` off `v` is the adjacency matrix of the induced graph by
  -- definition, so `congr 1` closes that factor and leaves the entry `A v v = 0`.
  congr 1
  simp

end SimpleGraph
