/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.IncMatrix.Oriented
public import TauCeti.Combinatorics.WeightedGraph.Laplacian.Basic
import Mathlib.Algebra.Order.Star.Real

/-!
# The Laplacian of edge weights on a simple graph

Real edge weights `w : Sym2 V → ℝ` on a simple graph `G` give the weight matrix
`W = G.weightMatrix w`, with entry `w s(x, y)` at adjacent `x`, `y` and `0` elsewhere; the weights
are read only on the edges of `G`. Its combinatorial Laplacian `L_w = D_w - W`, in the sense of
`TauCeti.WeightedGraph.laplacian`, is the weighted Laplacian of `G`. Unit weights give the
adjacency matrix, and hence Mathlib's `SimpleGraph.lapMatrix`.

For every orientation `O` of `G` the weighted Laplacian factors through the oriented incidence
matrix `B = G.orientedIncMatrix O ℝ` as `L_w = B diag(w) Bᵀ`, where the diagonal matrix carries the
weight of the edge under each chosen dart. No sign condition on the weights is needed for the
factorization; for nonnegative weights it shows that `L_w` is positive semidefinite. The
factorization is the form in which the matrix-tree theorems expand the minors of `L_w` by the
Cauchy–Binet formula.

## Main definitions

* `SimpleGraph.weightMatrix`: the weight matrix of edge weights.

## Main results

* `SimpleGraph.weightMatrix_one`: unit weights give the adjacency matrix.
* `SimpleGraph.degree_weightMatrix`: the weighted degree of a vertex is the sum of the weights of
  the edges at it.
* `SimpleGraph.orientedIncMatrix_mul_diagonal_mul_transpose`: `B diag(w) Bᵀ = L_w`.
* `SimpleGraph.posSemidef_laplacian_weightMatrix`: for nonnegative weights, `L_w` is positive
  semidefinite.

## References

* R. B. Bapat, *Graphs and Matrices*, 2nd ed., Springer, 2014, introduction to Chapter 4.
* M. Fiedler, *Matrices and Graphs in Geometry*, Encyclopedia of Mathematics and its
  Applications 139, Cambridge University Press, 2011, §6.1.
-/

public section

open Finset Matrix TauCeti TauCeti.WeightedGraph

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The weight matrix of edge weights `w` on `G`: the entry at adjacent vertices `x`, `y` is the
weight `w s(x, y)` of their edge, and every other entry is `0`. -/
def weightMatrix (w : Sym2 V → ℝ) : Matrix V V ℝ :=
  of fun x y => if G.Adj x y then w s(x, y) else 0

variable {G} {w : Sym2 V → ℝ}

/-- The entry of the weight matrix at `x`, `y` is `w s(x, y)` if `x` and `y` are adjacent and `0`
otherwise. -/
theorem weightMatrix_apply (w : Sym2 V → ℝ) (x y : V) :
    G.weightMatrix w x y = if G.Adj x y then w s(x, y) else 0 :=
  (rfl)

/-- The entry of the weight matrix at adjacent vertices is the weight of their edge. -/
@[simp]
theorem weightMatrix_apply_of_adj {x y : V} (h : G.Adj x y) : G.weightMatrix w x y = w s(x, y) := by
  simp [weightMatrix_apply, h]

/-- The entry of the weight matrix at nonadjacent vertices is `0`. -/
@[simp]
theorem weightMatrix_apply_of_not_adj {x y : V} (h : ¬G.Adj x y) : G.weightMatrix w x y = 0 := by
  simp [weightMatrix_apply, h]

/-- The weight matrix has zero diagonal. -/
theorem weightMatrix_apply_self (w : Sym2 V → ℝ) (x : V) : G.weightMatrix w x x = 0 :=
  weightMatrix_apply_of_not_adj (G.loopless.irrefl x)

/-- The weight matrix is symmetric. -/
theorem isSymm_weightMatrix (w : Sym2 V → ℝ) : (G.weightMatrix w).IsSymm := by
  ext x y
  simp only [transpose_apply, weightMatrix_apply, G.adj_comm, Sym2.eq_swap]

/-- Unit weights give the adjacency matrix. -/
@[simp]
theorem weightMatrix_one : G.weightMatrix 1 = G.adjMatrix ℝ := by
  ext x y
  simp [weightMatrix_apply, adjMatrix_apply]

/-- Nonnegative weights on the edges give a weighted graph. -/
theorem isWeightedGraph_weightMatrix (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) :
    IsWeightedGraph (G.weightMatrix w) where
  symm := isSymm_weightMatrix w
  nonneg x y := by
    by_cases h : G.Adj x y
    · simpa [h] using hw _ h
    · simp [h]

/-- Positive weights on the edges have the graph itself as their graph of positive weights. -/
theorem positiveGraph_weightMatrix (hw : ∀ e ∈ G.edgeSet, 0 < w e) :
    positiveGraph (G.weightMatrix w) = G := by
  ext x y
  rw [positiveGraph_adj_of_isSymm (isSymm_weightMatrix w)]
  by_cases h : G.Adj x y
  · simpa [h, h.ne] using hw _ h
  · simp [h]

/-- The weighted degree of a vertex is the sum of the weights of the edges at it. -/
@[simp]
theorem degree_weightMatrix [Fintype V] (w : Sym2 V → ℝ) (x : V) :
    WeightedGraph.degree (G.weightMatrix w) x = ∑ y ∈ G.neighborFinset x, w s(x, y) := by
  simp [degree_def, weightMatrix_apply, neighborFinset_eq_filter, sum_filter]

section Orientation

variable [DecidableEq V] [Fintype V]

/-- The weight summed over the darts from `x` to `y` is the entry of the weight matrix at
`x`, `y`: there is one such dart if `x` and `y` are adjacent and none otherwise. -/
private theorem sum_dart_fst_snd (w : Sym2 V → ℝ) (x y : V) :
    ∑ a : G.Dart with a.fst = x ∧ a.snd = y, w a.edge = G.weightMatrix w x y := by
  by_cases h : G.Adj x y
  · rw [weightMatrix_apply_of_adj h, sum_eq_single_of_mem (⟨(x, y), h⟩ : G.Dart) (by simp)]
    · simp
    · rintro a ha hne
      simp only [mem_filter, mem_univ, true_and] at ha
      exact absurd ((Dart.ext_iff _ _).2 (Prod.ext ha.1 ha.2)) hne
  · rw [weightMatrix_apply_of_not_adj h]
    refine sum_eq_zero fun a ha => ?_
    simp only [mem_filter, mem_univ, true_and] at ha
    exact absurd (ha.1 ▸ ha.2 ▸ a.adj) h

/-- The weight summed over the darts starting at `x` is the weighted degree of `x`. -/
private theorem sum_dart_fst (w : Sym2 V → ℝ) (x : V) :
    ∑ a : G.Dart with a.fst = x, w a.edge = WeightedGraph.degree (G.weightMatrix w) x := by
  rw [degree_def, ← sum_fiberwise _ (fun a : G.Dart => a.snd)]
  simp only [filter_filter, sum_dart_fst_snd]

/-- **The weighted Laplacian factors through the oriented incidence matrix**:
`B diag(w) Bᵀ = L_w` for every orientation, where the diagonal matrix carries the weight of the
edge under each chosen dart. -/
theorem orientedIncMatrix_mul_diagonal_mul_transpose (O : DoubledQuiver.Orientation G)
    [Fintype O.carrier] (w : Sym2 V → ℝ) :
    G.orientedIncMatrix O ℝ * diagonal (fun d : O.carrier => w d.val.edge) *
        (G.orientedIncMatrix O ℝ)ᵀ = laplacian (G.weightMatrix w) := by
  ext x y
  -- Write the entry as a sum over all darts, the chosen darts and their reversals: the reversal
  -- of a chosen dart `d` contributes the remaining terms of `B x d * B y d`.
  let f : G.Dart → ℝ := fun a =>
    (if a.fst = x then 1 else 0) * w a.edge *
      ((if a.fst = y then 1 else 0) - if a.snd = y then 1 else 0)
  have hsplit : (G.orientedIncMatrix O ℝ * diagonal (fun d : O.carrier => w d.val.edge) *
      (G.orientedIncMatrix O ℝ)ᵀ) x y = ∑ a, f a := by
    rw [← O.sum_add_sum_symm, ← sum_add_distrib, Matrix.mul_apply]
    refine sum_congr rfl fun d _ => ?_
    simp only [mul_diagonal, transpose_apply, orientedIncMatrix_apply, f, Dart.symm_toProd,
      Prod.fst_swap, Prod.snd_swap, Dart.edge_symm]
    ring
  rw [hsplit, laplacian_def, Matrix.sub_apply, diagonal_apply, ← sum_dart_fst, ← sum_dart_fst_snd]
  simp only [f, mul_sub, sum_sub_distrib, ite_zero_mul, one_mul, mul_ite, mul_one, mul_zero,
    ← sum_filter, filter_filter]
  split_ifs with hxy
  · subst hxy
    simp [and_comm]
  · rw [sum_eq_zero fun a ha => ?_]
    · simp [and_comm]
    · simp only [mem_filter, mem_univ, true_and] at ha
      grind

/-- **Nonnegative edge weights give a positive semidefinite Laplacian.** -/
theorem posSemidef_laplacian_weightMatrix (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) :
    (laplacian (G.weightMatrix w)).PosSemidef := by
  classical
  -- Orient `G` along some linear order on the vertices.
  let := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let O := DoubledQuiver.Orientation.ofLinearOrder G
  rw [← orientedIncMatrix_mul_diagonal_mul_transpose O w]
  have hD : (diagonal fun d : O.carrier => w d.val.edge).PosSemidef :=
    posSemidef_diagonal_iff.2 fun d => hw _ d.val.edge_mem
  simpa [conjTranspose_eq_transpose_of_trivial] using
    hD.mul_mul_conjTranspose_same (G.orientedIncMatrix O ℝ)

end Orientation

end SimpleGraph
