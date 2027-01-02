/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
import TauCeti.LinearAlgebra.Matrix.BilinearForm

/-!
# Congruence of nonsingular symmetric matrices to the identity

Over a field in which every element is a square, a symmetric invertible matrix is congruent
to the identity unless its form is nonzero and alternating. This exception can occur only
in characteristic two. We use the row convention for groups preserving a constant form.
The rows of the change-of-coordinates matrix form the orthonormal basis supplied by
`LinearMap.BilinForm.IsSymm.exists_basis_toMatrix_eq_one`.
-/

public section

namespace Matrix

open LinearMap.BilinForm

/-- Over a field in which every element is a square, a nonsingular symmetric matrix whose
form is zero or nonalternating is congruent to the identity in the row convention. -/
theorem IsSymm.exists_mul_mul_transpose_eq_one {K ι : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] {A : Matrix ι ι K} (hA : A.IsSymm) (hdet : A.det ≠ 0)
    (hsq : ∀ a : K, IsSquare a) (h : A.toBilin'.IsAlt → A.toBilin' = 0) :
    ∃ P : GL ι K, (P : Matrix ι ι K) * A * (P : Matrix ι ι K)ᵀ = 1 := by
  have hs := isSymm_toBilin'_iff_isSymm.mpr hA
  obtain ⟨v, hv⟩ := hs.exists_basis_toMatrix_eq_one hsq
    (nondegenerate_toBilin'_iff_det_ne_zero.mpr hdet) h
  let b := Pi.basisFun K ι
  let w := v.reindex (v.indexEquiv b)
  have hw : A.toBilin'.toMatrix w = 1 := by
    rw [toMatrix_reindex, hv, reindex_apply, submatrix_one_equiv]
  have hu : IsUnit (b.toMatrix w) :=
    @isUnit_of_invertible _ _ _ (b.invertibleToMatrix w)
  refine ⟨((isUnit_transpose _).mpr hu).unit, ?_⟩
  rw [IsUnit.unit_spec, transpose_transpose]
  have h := toMatrix_mul_basis_toMatrix (Pi.basisFun K ι) w A.toBilin'
  rwa [toMatrix_basisFun, toMatrix'_toBilin', hw] at h

end Matrix
