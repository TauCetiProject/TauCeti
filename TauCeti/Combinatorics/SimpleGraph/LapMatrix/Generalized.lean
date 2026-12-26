/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.LinearAlgebra.Matrix.IsDiag
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Basic

/-!
# Generalized Laplacians

A *generalized Laplacian* of a graph `G` is a real symmetric matrix which is negative on the
edges and zero at the distinct nonadjacent pairs; its diagonal is arbitrary. The Laplacian is one,
adding a diagonal matrix keeps the class, and a generalized Laplacian restricts along an induced
embedding of graphs. The generalized Laplacians of the edgeless graph are the diagonal matrices.

## Main definitions

* `SimpleGraph.IsGeneralizedLaplacian`: generalized Laplacians of a graph.

## Main results

* `SimpleGraph.IsGeneralizedLaplacian.add_diagonal`: adding a diagonal matrix.
* `SimpleGraph.IsGeneralizedLaplacian.submatrix`: restriction along an induced embedding.
* `SimpleGraph.isGeneralizedLaplacian_bot_iff`: the edgeless graph.
* `SimpleGraph.isGeneralizedLaplacian_lapMatrix`: the Laplacian is a generalized Laplacian.

## References

* A. E. Brouwer, W. H. Haemers, *Spectra of Graphs*, Springer, 2012, §7.3, p. 102.
* The definition also appears in B. Braams, `lean-ASGT`, `ASGT/LaplacianSpectra/NodalDomains.lean`
  (<https://github.com/bjbraams/lean-ASGT>).
-/

public section

open Matrix

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {M : Matrix V V ℝ}

/-- A **generalized Laplacian** of `G`: a real symmetric matrix with negative entries on edges and
zero entries at distinct nonadjacent pairs; the diagonal is arbitrary. -/
structure IsGeneralizedLaplacian (G : SimpleGraph V) (M : Matrix V V ℝ) : Prop where
  isHermitian : M.IsHermitian
  neg_of_adj : ∀ x y, G.Adj x y → M x y < 0
  eq_zero_of_not_adj : ∀ x y, x ≠ y → ¬ G.Adj x y → M x y = 0

/-- Adding a diagonal matrix to a generalized Laplacian gives a generalized Laplacian. -/
theorem IsGeneralizedLaplacian.add_diagonal [DecidableEq V] (hM : G.IsGeneralizedLaplacian M)
    (d : V → ℝ) : G.IsGeneralizedLaplacian (M + diagonal d) where
  isHermitian := hM.isHermitian.add (isHermitian_diagonal d)
  neg_of_adj x y h := by simpa [h.ne] using hM.neg_of_adj x y h
  eq_zero_of_not_adj x y hne h := by simpa [hne] using hM.eq_zero_of_not_adj x y hne h

/-- Restricting a generalized Laplacian along an induced embedding of graphs (for instance an
isomorphism, or the inclusion of an induced subgraph) gives a generalized Laplacian. -/
theorem IsGeneralizedLaplacian.submatrix {M : Matrix W W ℝ} (hM : H.IsGeneralizedLaplacian M)
    (e : G ↪g H) : G.IsGeneralizedLaplacian (M.submatrix e e) where
  isHermitian := hM.isHermitian.submatrix e
  neg_of_adj _ _ h := hM.neg_of_adj _ _ (e.map_adj_iff.2 h)
  eq_zero_of_not_adj _ _ hne h :=
    hM.eq_zero_of_not_adj _ _ (e.injective.ne hne) (e.map_adj_iff.not.2 h)

/-- The generalized Laplacians of the edgeless graph are the diagonal matrices. -/
theorem isGeneralizedLaplacian_bot_iff [DecidableEq V] :
    (⊥ : SimpleGraph V).IsGeneralizedLaplacian M ↔ ∃ d : V → ℝ, M = diagonal d := by
  refine ⟨fun h ↦ ⟨M.diag, (IsDiag.diagonal_diag fun x y hxy ↦
    h.eq_zero_of_not_adj x y hxy (by simp)).symm⟩, ?_⟩
  rintro ⟨d, rfl⟩
  exact ⟨isHermitian_diagonal d, by simp, fun x y hxy _ ↦ isDiag_diagonal d hxy⟩

/-- The Laplacian is a generalized Laplacian. -/
theorem isGeneralizedLaplacian_lapMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.IsGeneralizedLaplacian (G.lapMatrix ℝ) where
  isHermitian := G.isHermitian_lapMatrix ℝ
  neg_of_adj x y h := by simp [G.lapMatrix_apply_of_ne h.ne, h]
  eq_zero_of_not_adj x y hne h := by simp [G.lapMatrix_apply_of_ne hne, h]

end SimpleGraph
