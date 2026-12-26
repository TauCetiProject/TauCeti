/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Strictly diagonally dominant Hermitian matrices are positive definite

By Gershgorin's circle theorem, a Hermitian matrix whose diagonal entries exceed the absolute sums
of the other entries of their rows has only positive eigenvalues.

## Main declarations

* `Matrix.IsHermitian.posDef_of_sum_row_lt_diag`: such a matrix is positive definite.
-/

public section

open Finset
open scoped ComplexOrder

namespace Matrix.IsHermitian

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}

/-- A Hermitian matrix `A` with `∑_{j ≠ k} ‖A k j‖ < A k k` for every `k` is positive definite. -/
theorem posDef_of_sum_row_lt_diag (hA : A.IsHermitian)
    (h : ∀ k, ∑ j ∈ univ.erase k, ‖A k j‖ < RCLike.re (A k k)) : A.PosDef := by
  refine hA.posDef_iff_eigenvalues_pos.mpr fun i ↦ ?_
  have hi : Module.End.HasEigenvalue A.mulVecLin (hA.eigenvalues i : 𝕜) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector
      (x := (hA.eigenvectorBasis i).ofLp) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff, mulVecLin_apply, hA.mulVec_eigenvectorBasis,
        RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    · simpa using hA.eigenvectorBasis.orthonormal.ne_zero i
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hi
  have hre := (RCLike.abs_re_le_norm _).trans (mem_closedBall_iff_norm.mp hk)
  rw [map_sub, RCLike.ofReal_re] at hre
  linarith [neg_le_of_abs_le hre, h k]

end Matrix.IsHermitian
