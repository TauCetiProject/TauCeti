/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.WeightedDigraph.MatrixTree

/-!
# Arborescence sums of balanced directed weights

Weights are balanced when the total incoming and outgoing weights agree at each vertex.
For balanced weights over a commutative ring, the weighted sum of spanning arborescences
converging to a root is independent of the root and agrees with the sum for the transposed
weights. Thus the sums of arborescences converging to and diverging from a root agree.
Neither connectivity nor positivity is required, and loop weights are arbitrary.

The main identity `TauCeti.arborescenceSum_eq_transpose_of_sum_eq_sum` allows different roots
on its two sides. `TauCeti.arborescenceSum_eq_of_sum_eq_sum` gives root independence,
and `TauCeti.sum_arborescenceSum_of_sum_eq_sum` the sum over all roots.
These follow from the adjugate matrix-tree theorem, since the out-degree Laplacian of
balanced transposed weights is the transpose of the original Laplacian.

## References

* R. P. Stanley, *Topics in Algebraic Combinatorics*, author's draft of 1 February 2013,
  Chapter 10, Corollary 10.3, p. 193 (the balanced multidigraph case).
-/

public section

open Finset Matrix

namespace TauCeti

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

/-- For balanced directed weights, the arborescence sum at any root equals the sum for the
transposed weights at any other root. In particular, the sums of arborescences converging
to and diverging from a fixed root agree. -/
theorem arborescenceSum_eq_transpose_of_sum_eq_sum {w : V → V → R}
    (h : ∀ v, ∑ u, w v u = ∑ u, w u v) (r s : V) :
    arborescenceSum w r = arborescenceSum (fun u v ↦ w v u) s := by
  calc
    arborescenceSum w r = (outLaplacian w).adjugate s r :=
      (adjugate_outLaplacian w s r).symm
    _ = (outLaplacian (fun u v ↦ w v u)).adjugate r s := by
      rw [outLaplacian_transpose_of_sum_eq_sum h, ← adjugate_transpose, transpose_apply]
    _ = arborescenceSum (fun u v ↦ w v u) s := adjugate_outLaplacian _ r s

/-- The arborescence sum of balanced directed weights is independent of the root. -/
theorem arborescenceSum_eq_of_sum_eq_sum {w : V → V → R}
    (h : ∀ v, ∑ u, w v u = ∑ u, w u v) (r s : V) :
    arborescenceSum w r = arborescenceSum w s :=
  (arborescenceSum_eq_transpose_of_sum_eq_sum h r s).trans
    (arborescenceSum_eq_transpose_of_sum_eq_sum h s s).symm

/-- For balanced directed weights, summing the arborescence sums over all roots multiplies the sum
at any one root by the number of vertices. -/
theorem sum_arborescenceSum_of_sum_eq_sum {w : V → V → R}
    (h : ∀ v, ∑ u, w v u = ∑ u, w u v) (r : V) :
    ∑ s, arborescenceSum w s = Fintype.card V * arborescenceSum w r := by
  simp [arborescenceSum_eq_of_sum_eq_sum h _ r, card_univ]

end TauCeti
