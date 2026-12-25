/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Triangular factors and triangular similarities

Two facts about products with an upper triangular matrix `N`.

If `M * N` is upper triangular and the diagonal entries of `N`, except possibly the last one, are
nonzero, then `M` is upper triangular. When `N` is nonsingular this is `M = (M * N) * N⁻¹`; the
statement here also covers a singular `N` whose only vanishing diagonal entry is the last one. That
case is what the uniqueness of the LU factorization of a singular matrix and the convergence of the
QR algorithm at a zero eigenvalue need.

A similarity by a nonsingular upper triangular matrix keeps an upper triangular matrix upper
triangular, and keeps its diagonal.

## Main results

* `Matrix.IsUpperTriangular.of_mul_right`: `M` is upper triangular if `M * N` is.
* `Matrix.IsUpperTriangular.mul_mul_inv`, `Matrix.IsUpperTriangular.diag_mul_mul_inv`: the
  similarity `T * M * T⁻¹` is upper triangular with the diagonal of `M`.
-/

public section

namespace Matrix

variable {m R : Type*} [Fintype m] [LinearOrder m]

/-- If `M * N` and `N` are upper triangular and the diagonal entries of `N`, except possibly the
one at the largest index, are nonzero, then `M` is upper triangular. -/
theorem IsUpperTriangular.of_mul_right [NonUnitalNonAssocSemiring R] [NoZeroDivisors R]
    {M N : Matrix m m R} (hN : N.IsUpperTriangular) (hdiag : ∀ j, ¬ IsMax j → N j j ≠ 0)
    (hMN : (M * N).IsUpperTriangular) : M.IsUpperTriangular := by
  suffices h : ∀ j i, j < i → M i j = 0 from fun i j hji ↦ h j i hji
  -- Column by column: in `(M * N) i j = 0` for `j < i`, the earlier columns of `M` and the entries
  -- of `N` below the diagonal leave `M i j * N j j`.
  intro j
  induction j using WellFoundedLT.induction with
  | _ j ih =>
    intro i hji
    have hsum : (M * N) i j = 0 := hMN hji
    rw [Matrix.mul_apply, Finset.sum_eq_single j _ (by simp)] at hsum
    · exact (mul_eq_zero.mp hsum).resolve_right (hdiag j (not_isMax_of_lt hji))
    · intro k _ hkj
      rcases lt_or_gt_of_ne hkj with hk | hk
      · rw [ih k hk i (hk.trans hji), zero_mul]
      · rw [hN hk, mul_zero]

section CommRing

variable [CommRing R] {T M : Matrix m m R}

/-- A similarity by an upper triangular matrix keeps an upper triangular matrix upper
triangular. -/
theorem IsUpperTriangular.mul_mul_inv (hT : T.IsUpperTriangular) (hM : M.IsUpperTriangular) :
    (T * M * T⁻¹).IsUpperTriangular := by
  by_cases hdet : IsUnit T.det
  · let _ := invertibleOfIsUnitDet T hdet
    exact (hT.mul hM).mul (blockTriangular_inv_of_blockTriangular hT)
  · rw [nonsing_inv_apply_not_isUnit T hdet, Matrix.mul_zero]
    exact BlockTriangular.zero

/-- A similarity by a nonsingular upper triangular matrix keeps the diagonal of an upper
triangular matrix. -/
theorem IsUpperTriangular.diag_mul_mul_inv (hT : T.IsUpperTriangular) (hM : M.IsUpperTriangular)
    (hdet : IsUnit T.det) : (T * M * T⁻¹).diag = M.diag := by
  let _ := invertibleOfIsUnitDet T hdet
  funext i
  have h1 := inv_apply_diag_mul_of_isUpperTriangular hT i
  have hTM : (T * M).IsUpperTriangular := hT.mul hM
  rw [hTM.diag_mul (blockTriangular_inv_of_blockTriangular hT), hT.diag_mul hM]
  simp only [Pi.mul_apply, diag_apply]
  rw [mul_comm (T i i), mul_assoc, mul_comm (T i i), h1, mul_one]

end CommRing

end Matrix
