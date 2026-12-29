/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.WeightedDigraph.MatrixTree
import TauCeti.Combinatorics.SimpleGraph.Arborescence

/-!
# Arborescences of the complete digraph

On a finite vertex type with `n` elements, every parent function is a candidate arborescence of
the complete digraph, so the arborescences converging to a root `r` are counted by Cayley's
formula `TauCeti.card_isArborescence`: there are `n ^ (n - 2)` of them, for instance `16` on four
vertices. Giving every arc the same weight `c`, the arborescence sum at `r` is therefore
`n ^ (n - 2) * c ^ (n - 1)`, each arborescence having `n - 1` arcs.

The out-degree Laplacian of the constant weights `c` is `c • (n • 1 - J)`, with `J` the all-ones
matrix; loops do not enter it, so it is `c` times the Laplacian of the complete graph. By the
directed matrix-tree theorem its principal minor at any root, the determinant of the reduced
Laplacian on the `n - 1` vertices other than the root, is the arborescence sum
`n ^ (n - 2) * c ^ (n - 1)`. For unit weights this is the determinant `n ^ (n - 2)` of the reduced
Laplacian `n • 1 - J`.

## Main results

* `TauCeti.arborescenceSum_const`: the arborescence sum of constant weights `c`, over a
  commutative semiring, is `n ^ (n - 2) * c ^ (n - 1)`.
* `TauCeti.outLaplacian_const`: the out-degree Laplacian of constant weights `c` is
  `c • (n • 1 - J)`.
* `TauCeti.det_submatrix_outLaplacian_const`: its principal minors are
  `n ^ (n - 2) * c ^ (n - 1)`.

## References

* R. P. Stanley, *Topics in Algebraic Combinatorics*, author's draft, version of 1 February
  2013, Chapter 10, Theorem 10.4, p. 193 (the directed matrix-tree theorem).
-/

public section

open Finset Matrix

namespace TauCeti

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On a finite vertex type with `n` elements, the arborescence sum of the constant weights `c`
at any root is `n ^ (n - 2) * c ^ (n - 1)`: there are `n ^ (n - 2)` arborescences, each with
`n - 1` arcs. -/
@[simp]
theorem arborescenceSum_const {R : Type*} [CommSemiring R] (c : R) (r : V) :
    arborescenceSum (fun _ _ ↦ c) r =
      Fintype.card V ^ (Fintype.card V - 2) * c ^ (Fintype.card V - 1) := by
  rw [arborescenceSum_def]
  simp only [prod_const, card_erase_of_mem (mem_univ r), card_univ, sum_const, nsmul_eq_mul]
  rw [← Fintype.card_subtype, card_isArborescence, Nat.cast_pow]

/-- The out-degree Laplacian of the constant weights `c` on a vertex type with `n` elements is
`c • (n • 1 - J)`, where `J` is the all-ones matrix. -/
theorem outLaplacian_const {R : Type*} [NonAssocRing R] (c : R) :
    outLaplacian (fun _ _ ↦ c : V → V → R) =
      c • ((Fintype.card V : Matrix V V R) - of fun _ _ ↦ 1) := by
  refine (outLaplacian_eq_outLaplacian_iff.2 fun u v h ↦ ?_).trans
    ((outLaplacian_smul c ((⊤ : SimpleGraph V).adjMatrix R)).trans ?_)
  · -- The weights are functions, so the scalar acts entrywise on the adjacency matrix.
    change c = c * (⊤ : SimpleGraph V).adjMatrix R u v
    simp [h]
  · -- `lapMatrix_top` writes the all-ones matrix as `of 1`, which unfolds to `of fun _ _ ↦ 1`.
    rw [outLaplacian_adjMatrix, SimpleGraph.lapMatrix_top]
    rfl

/-- **The reduced Laplacian of the complete digraph.** On a vertex type with `n` elements, the
determinant of the out-degree Laplacian `c • (n • 1 - J)` of the constant weights `c`, with the
row and the column of any vertex deleted, is `n ^ (n - 2) * c ^ (n - 1)`. -/
theorem det_submatrix_outLaplacian_const {R : Type*} [CommRing R] (c : R) (r : V) :
    ((outLaplacian fun _ _ ↦ c : Matrix V V R).submatrix ((↑) : {v // v ≠ r} → V) (↑)).det =
      Fintype.card V ^ (Fintype.card V - 2) * c ^ (Fintype.card V - 1) := by
  rw [det_submatrix_outLaplacian, arborescenceSum_const]

end TauCeti
