/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Tropical Hadamard bound

Each permutation selects one entry from each row and each column of a square polynomial matrix.
The natural degree of the determinant is at most the largest sum of the selected natural degrees.

## Main results

* `Matrix.natDegree_det_le_sup`: Bounds the determinant degree by the maximum over permutations.

## References

* `FSSpectral.Condensed.Shtuka.natDegree_det_le_sup` in
  `FSSpectral/Condensed/Shtuka/Tropical.lean`.
-/

public section

open scoped BigOperators Polynomial

namespace Matrix

/-- The natural degree of the determinant is at most the largest sum of entry degrees over
permutations, with the zero polynomial assigned natural degree zero. -/
theorem natDegree_det_le_sup {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (A : Matrix n n R[X]) :
    A.det.natDegree ≤
      Finset.univ.sup (fun σ : Equiv.Perm n ↦ ∑ i, (A (σ i) i).natDegree) := by
  rw [Matrix.det_apply']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_intCast, zero_add]
  exact (Polynomial.natDegree_prod_le Finset.univ (fun i ↦ A (σ i) i)).trans
    (Finset.le_sup (f := fun τ : Equiv.Perm n ↦ ∑ i, (A (τ i) i).natDegree)
      (Finset.mem_univ σ))

end Matrix
