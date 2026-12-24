/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Classical
import TauCeti.Algebra.Lie.Orthogonal.Basic

/-!
# Exchanging the two blocks of the indefinite orthogonal Lie algebra

Exchanging the two blocks of indices of `p ⊕ q` turns the Gram matrix `diag(1_p, -1_q)` into the
negative of `diag(1_q, -1_p)`. A form and its negative have the same skew-adjoint matrices, so
renaming the indices along `Equiv.sumComm p q` carries `𝔰𝔬(p, q)` onto `𝔰𝔬(q, p)`.

## Main definitions

* `LieAlgebra.Orthogonal.so'Comm`: the isomorphism `𝔰𝔬(p, q) ≃ 𝔰𝔬(q, p)`.

## Main results

* `LieAlgebra.Orthogonal.indefiniteDiagonal_submatrix_sum_swap_sum_swap`: exchanging the
  blocks turns `diag(1_p, -1_q)` into `-diag(1_q, -1_p)`.
-/

public section

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.Orthogonal

variable (p q R : Type*) [CommRing R] [DecidableEq p] [DecidableEq q]

/-- Exchanging the two blocks of indices turns the Gram matrix `diag(1_p, -1_q)` into the negative
of `diag(1_q, -1_p)`. -/
@[simp]
theorem indefiniteDiagonal_submatrix_sum_swap_sum_swap :
    (indefiniteDiagonal p q R).submatrix Sum.swap Sum.swap = -indefiniteDiagonal q p R := by
  simp [indefiniteDiagonal_eq_fromBlocks, fromBlocks_neg]

variable [Fintype p] [Fintype q]

/-- The isomorphism `𝔰𝔬(p, q) ≃ 𝔰𝔬(q, p)` exchanging the two blocks of indices. -/
def so'Comm : so' p q R ≃ₗ⁅R⁆ so' q p R :=
  (LieEquiv.ofEq (so' p q R) (skewAdjointMatricesLieSubalgebra (indefiniteDiagonal p q R))
    (by rw [so'])).trans <|
  (skewAdjointMatricesLieSubalgebraEquivTranspose (indefiniteDiagonal p q R)
    (reindexAlgEquiv R R (Equiv.sumComm p q)) (fun _ ↦ by simp)).trans <|
  LieEquiv.ofEq _ _ <| by
    ext A
    have h : reindexAlgEquiv R R (Equiv.sumComm p q) (indefiniteDiagonal p q R) =
        (-1 : Rˣ) • indefiniteDiagonal q p R := by
      simp
    rw [h, LieSubalgebra.mem_coe, LieSubalgebra.mem_coe,
      mem_skewAdjointMatricesLieSubalgebra_unit_smul, so']

variable {p q R}

/-- The underlying matrix of `so'Comm p q R X` is that of `X` with its two blocks of indices
exchanged. -/
@[simp]
theorem coe_so'Comm_apply (X : so' p q R) :
    (so'Comm p q R X : Matrix (q ⊕ p) (q ⊕ p) R) =
      (X : Matrix (p ⊕ q) (p ⊕ q) R).submatrix Sum.swap Sum.swap := by
  rw [so'Comm, LieEquiv.trans_apply, LieEquiv.trans_apply, LieEquiv.ofEq_apply,
    skewAdjointMatricesLieSubalgebraEquivTranspose_apply, LieEquiv.ofEq_apply]
  simp

/-- The inverse of the exchange of blocks is the exchange of blocks. -/
@[simp]
theorem so'Comm_symm : (so'Comm p q R).symm = so'Comm q p R := by
  ext1 X
  rw [LieEquiv.symm_apply_eq]
  ext1
  simp

end LieAlgebra.Orthogonal
