/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Combinatorics.WeightedDigraph.MatrixTree
import TauCeti.Combinatorics.WeightedDigraph.Balanced
import TauCeti.LinearAlgebra.Matrix.Charpoly.Derivative

/-!
# Arborescence sums and the characteristic polynomial of the Laplacian

Let `L` be the out-degree Laplacian of directed weights on a finite vertex type with `n` elements.
The sum of the arborescence sums over all roots is the trace of the adjugate of `L`, by the
directed matrix-tree theorem, and so it can be read off the characteristic polynomial of `L`: it is
`(-1) ^ (n - 1)` times the coefficient of `X`. Since `det L = 0`, it is also the product of the
eigenvalues of `L` with one copy of `0` removed, whenever the characteristic polynomial splits.

For balanced weights, those whose total incoming and outgoing weights agree at each vertex, the
arborescence sum does not depend on the root, so both formulas compute `n` times the arborescence
sum at any single root. Without balance they compute only the sum over the roots: for two vertices
joined by arcs of weights `b` and `c`, the eigenvalues are `0` and `b + c`, and the arborescence
sums at the two roots are `c` and `b`.

No connectivity is assumed. If `0` is a multiple eigenvalue, both sides of the eigenvalue formulas
vanish.

## Main results

* `TauCeti.sum_arborescenceSum_eq_coeff_charpoly` and
  `TauCeti.card_mul_arborescenceSum_eq_coeff_charpoly`: the coefficient formulas, for arbitrary and
  for balanced weights over a commutative ring.
* `TauCeti.sum_arborescenceSum_eq_prod_roots` and
  `TauCeti.card_mul_arborescenceSum_eq_prod_roots`: the eigenvalue formulas, for arbitrary and for
  balanced weights over an integral domain in which the characteristic polynomial splits.

## References

* R. P. Stanley, *Topics in Algebraic Combinatorics*, author's draft of 1 February 2013,
  Lemma 9.9, p. 177, and Corollary 10.5, p. 194.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press, 1999,
  Lemma 5.6.5 and Corollary 5.6.6.
* The formalization of the latter results for finite digraphs over `ℂ` in
  `EnumerativeCombinatorics/Digraph/LaplacianEigenvalues.lean` of
  https://github.com/AxiomMath/EnumerativeCombinatorics, at commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache 2.0, Copyright 2026 Colin Defant). The balanced
  statements here are adapted from its
  `EnumerativeCombinatorics.coeff_one_det_map_C_sub_X_smul_one` and
  `EnumerativeCombinatorics.FinDigraph.IsBalanced.numOrientedTrees_eq_prod_complexEigenvalues`.
-/

public section

open Finset Matrix

namespace TauCeti

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

/-- The trace of the adjugate of the out-degree Laplacian is the sum of the arborescence sums over
all roots. -/
theorem trace_adjugate_outLaplacian (w : V → V → R) :
    (outLaplacian w).adjugate.trace = ∑ r, arborescenceSum w r := by
  simp [trace, adjugate_outLaplacian]

/-- The sum of the arborescence sums over all roots is `(-1) ^ (n - 1)` times the coefficient of
`X` in the characteristic polynomial of the out-degree Laplacian, `n` being the number of
vertices. -/
theorem sum_arborescenceSum_eq_coeff_charpoly (w : V → V → R) :
    ∑ r, arborescenceSum w r =
      (-1) ^ (Fintype.card V - 1) * (outLaplacian w).charpoly.coeff 1 := by
  rw [← trace_adjugate_outLaplacian, trace_adjugate_eq_sign_charpoly_coeff]

/-- For balanced weights on `n` vertices, `n` times the arborescence sum at any root is
`(-1) ^ (n - 1)` times the coefficient of `X` in the characteristic polynomial of the out-degree
Laplacian. -/
theorem card_mul_arborescenceSum_eq_coeff_charpoly {w : V → V → R}
    (h : ∀ v, ∑ u, w v u = ∑ u, w u v) (r : V) :
    Fintype.card V * arborescenceSum w r =
      (-1) ^ (Fintype.card V - 1) * (outLaplacian w).charpoly.coeff 1 := by
  rw [← sum_arborescenceSum_eq_coeff_charpoly, ← sum_arborescenceSum_of_sum_eq_sum h]

variable [IsDomain R] [DecidableEq R]

/-- If the characteristic polynomial of the out-degree Laplacian splits, the sum of the
arborescence sums over all roots is the product of the eigenvalues of the Laplacian, counted with
multiplicity, with one copy of `0` removed. -/
theorem sum_arborescenceSum_eq_prod_roots [Nonempty V] {w : V → V → R}
    (hsplit : (outLaplacian w).charpoly.Splits) :
    ∑ r, arborescenceSum w r = ((outLaplacian w).charpoly.roots.erase 0).prod := by
  rw [← trace_adjugate_outLaplacian,
    trace_adjugate_eq_prod_roots_charpoly_of_splits hsplit (det_outLaplacian_eq_zero w)]

/-- **The eigenvalue form of the directed matrix-tree theorem.** For balanced weights on `n`
vertices whose out-degree Laplacian has a split characteristic polynomial, `n` times the
arborescence sum at any root is the product of the eigenvalues of the Laplacian, counted with
multiplicity, with one copy of `0` removed. -/
theorem card_mul_arborescenceSum_eq_prod_roots {w : V → V → R}
    (h : ∀ v, ∑ u, w v u = ∑ u, w u v) (hsplit : (outLaplacian w).charpoly.Splits) (r : V) :
    Fintype.card V * arborescenceSum w r = ((outLaplacian w).charpoly.roots.erase 0).prod := by
  have : Nonempty V := ⟨r⟩
  rw [← sum_arborescenceSum_eq_prod_roots hsplit, ← sum_arborescenceSum_of_sum_eq_sum h]

end TauCeti
