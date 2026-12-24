/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Gershgorin discs and roots of the characteristic polynomial

Mathlib's `eigenvalue_mem_ball` is **Gershgorin's circle theorem** for the eigenvalues of
`Matrix.mulVecLin A`: each eigenvalue of a square matrix `A` over a normed field lies in a closed
disc about a diagonal entry `A k k` with radius the deleted row sum `∑ j ≠ k, ‖A k j‖`. This file
states it for the roots of the characteristic polynomial, and for the matrices
`diagonal A.diag + t • (A - diagonal A.diag)` with `‖t‖ ≤ 1`, which keep the diagonal of `A`
and scale its off-diagonal entries by `t`. Their discs lie in the discs of `A`, as the discs of
every matrix with the diagonal of `A` and smaller deleted row sums do.

## Main statements

* `Matrix.exists_mem_closedBall_of_isRoot_charpoly`: each root of `A.charpoly` lies in a
  Gershgorin disc of `A`.
* `Matrix.exists_mem_closedBall_of_isRoot_charpoly_of_diag_eq`: if `B` has the diagonal of `A` and
  deleted row sums at most those of `A`, each root of `B.charpoly` lies in a Gershgorin disc of
  `A`.
* `Matrix.exists_mem_closedBall_of_isRoot_charpoly_diagonal_add_smul`: for `‖t‖ ≤ 1`, each root of
  the characteristic polynomial of `diagonal A.diag + t • (A - diagonal A.diag)` lies in a
  Gershgorin disc of `A`.

## References

* Yousef Saad, *Numerical Methods for Large Eigenvalue Problems*, 2nd edition, SIAM (2011),
  Theorems 3.11 and 3.12 (pp. 77–78).
-/

public section

open Metric

namespace Matrix

variable {n K : Type*} [Fintype n] [DecidableEq n] [NormedField K]

/-- **Gershgorin's circle theorem for the characteristic polynomial.** Each root `μ` of the
characteristic polynomial of a square matrix `A` lies in the closed disc about some diagonal entry
`A k k` with radius `∑ j ≠ k, ‖A k j‖`. -/
theorem exists_mem_closedBall_of_isRoot_charpoly {A : Matrix n n K} {μ : K}
    (hμ : A.charpoly.IsRoot μ) :
    ∃ k, μ ∈ closedBall (A k k) (∑ j ∈ Finset.univ.erase k, ‖A k j‖) :=
  eigenvalue_mem_ball ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).2
    (by rwa [charpoly_mulVecLin]))

/-- **Gershgorin discs under shrinking.** Let `B` have the diagonal of `A` and deleted row sums at
most those of `A`. Each root of the characteristic polynomial of `B` lies in a Gershgorin disc of
`A`. -/
theorem exists_mem_closedBall_of_isRoot_charpoly_of_diag_eq {A B : Matrix n n K}
    (hdiag : ∀ i, B i i = A i i)
    (hrow : ∀ i, ∑ k ∈ Finset.univ.erase i, ‖B i k‖ ≤ ∑ k ∈ Finset.univ.erase i, ‖A i k‖)
    {μ : K} (hμ : B.charpoly.IsRoot μ) :
    ∃ k, μ ∈ closedBall (A k k) (∑ j ∈ Finset.univ.erase k, ‖A k j‖) := by
  obtain ⟨k, hk⟩ := exists_mem_closedBall_of_isRoot_charpoly hμ
  rw [hdiag k] at hk
  exact ⟨k, closedBall_subset_closedBall (hrow k) hk⟩

/-- For `‖t‖ ≤ 1`, the matrix `diagonal A.diag + t • (A - diagonal A.diag)` has the diagonal of
`A` and the off-diagonal entries of `A` scaled by `t`. Each root of its characteristic polynomial
lies in a Gershgorin disc of `A`. -/
theorem exists_mem_closedBall_of_isRoot_charpoly_diagonal_add_smul {A : Matrix n n K} {t : K}
    (ht : ‖t‖ ≤ 1) {μ : K}
    (hμ : (diagonal A.diag + t • (A - diagonal A.diag)).charpoly.IsRoot μ) :
    ∃ k, μ ∈ closedBall (A k k) (∑ j ∈ Finset.univ.erase k, ‖A k j‖) := by
  refine exists_mem_closedBall_of_isRoot_charpoly_of_diag_eq (fun i => by simp)
    (fun i => Finset.sum_le_sum fun j hj => ?_) hμ
  have hij : (diagonal A.diag + t • (A - diagonal A.diag)) i j = t * A i j := by
    simp [diagonal_apply_ne _ (Finset.ne_of_mem_erase hj).symm]
  rw [hij, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) ht

end Matrix
