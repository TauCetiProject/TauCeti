/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Kronecker products of symmetric and positive definite matrices

The block-diagonal product `1 ⊗ₖ A` preserves positive definiteness over any star ring with
an additive order. Both index types may be infinite, since positive definiteness tests only
finitely supported vectors. This covers orthogonal sums of copies of one rational Gram matrix.
The symmetry result needs only multiplication. Conversely, over a field the determinant of a
Kronecker product splits into powers of the determinants of its factors, so a positive definite
Kronecker product has positive definite positive semidefinite factors; the other index type must
be nonempty, since an empty factor makes the product the empty matrix.

## Main results

* `Matrix.IsSymm.kronecker`: the Kronecker product of symmetric matrices is symmetric.
* `Matrix.PosDef.one_kronecker`: if `A` is positive definite, so is `1 ⊗ₖ A`.
* `Matrix.PosDef.of_kronecker_left`, `Matrix.PosDef.of_kronecker_right`: over a field, a
  positive semidefinite factor of a positive definite Kronecker product is positive definite when
  the other factor's index type is nonempty.
-/

public section

open scoped Kronecker

namespace Matrix

variable {R m n : Type*}

/-- The Kronecker product of symmetric matrices is symmetric. -/
theorem IsSymm.kronecker [Mul R] {A : Matrix m m R} {B : Matrix n n R}
    (hA : A.IsSymm) (hB : B.IsSymm) : (A ⊗ₖ B).IsSymm := by
  rw [IsSymm, ← kroneckerMap_transpose, hA.eq, hB.eq]

/-- If `A` is positive definite, then so is the block-diagonal matrix `1 ⊗ₖ A`. -/
theorem PosDef.one_kronecker [Ring R] [PartialOrder R] [StarRing R]
    [IsOrderedAddMonoid R] [DecidableEq m] {A : Matrix n n R}
    (hA : A.PosDef) : ((1 : Matrix m m R) ⊗ₖ A).PosDef := by
  rw [Matrix.one_kronecker, Matrix.reindex_apply]
  exact (Matrix.posDef_submatrix_equiv _).2 (Matrix.posDef_blockDiagonal_iff.2 fun _ ↦ hA)

section Field

variable {K : Type*} [Field K] [PartialOrder K] [StarRing K] [StarOrderedRing K] [Finite m]
  [Finite n] {A : Matrix m m K} {B : Matrix n n K}

/-- If a Kronecker product `A ⊗ₖ B` is positive definite and the right index type is nonempty,
then the positive semidefinite left factor `A` is positive definite. -/
theorem PosDef.of_kronecker_left [Nonempty n] (h : (A ⊗ₖ B).PosDef) (hA : A.PosSemidef) :
    A.PosDef := by
  classical
  cases nonempty_fintype m
  cases nonempty_fintype n
  have hdet := (isUnit_iff_isUnit_det _).mp h.isUnit
  rw [det_kronecker, IsUnit.mul_iff] at hdet
  rw [hA.posDef_iff_det_ne_zero]
  exact (isUnit_pow_iff Fintype.card_ne_zero).mp hdet.1 |>.ne_zero

/-- If a Kronecker product `A ⊗ₖ B` is positive definite and the left index type is nonempty,
then the positive semidefinite right factor `B` is positive definite. -/
theorem PosDef.of_kronecker_right [Nonempty m] (h : (A ⊗ₖ B).PosDef) (hB : B.PosSemidef) :
    B.PosDef := by
  -- Swapping the two coordinates of `A ⊗ₖ B` gives `B ⊗ₖ A`.
  have hswap : (A ⊗ₖ B).submatrix Prod.swap Prod.swap = B ⊗ₖ A := by
    ext ⟨_, _⟩ ⟨_, _⟩
    simp [mul_comm]
  exact (hswap ▸ h.submatrix Prod.swap_injective).of_kronecker_left hB

end Field

end Matrix
