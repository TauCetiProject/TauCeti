/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Gram.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Plucker
import TauCeti.LinearAlgebra.Matrix.Determinant.AddSmulOne

/-!
# A lower bound for the determinant of the identity plus a Gram matrix

For a rectangular matrix `Z` over a commutative ring with a compatible linear order,
`Matrix.one_le_det_one_add_transpose_mul_self` gives `1 ≤ (1 + Zᵀ * Z).det`.
Each principal minor of `Zᵀ * Z` is the Gram determinant of a subset of the columns of
`Z`, so all terms in the principal minor expansion are nonnegative and the empty minor
contributes one. Applying the bound to the transpose gives the same lower bound for
the Gram matrix of the rows plus the identity, even when the ring has zero divisors.
-/

public section

namespace Matrix

variable {m n R : Type*} [Fintype m]

/-- Adding the Gram matrix of the columns of `Z` to the identity gives determinant at least one. -/
theorem one_le_det_one_add_transpose_mul_self [DecidableEq n] [Fintype n]
    [CommRing R] [LinearOrder R] [IsOrderedRing R] (Z : Matrix m n R) :
    1 ≤ (1 + Zᵀ * Z).det := by
  rw [add_comm]
  -- Each principal minor of Zᵀ * Z is itself a Gram determinant.
  simpa only [one_pow, one_smul, principalMinor_univ] using
    pow_card_le_principalMinor_add_smul_one (M := Zᵀ * Z) (s := Finset.univ) (fun s _ ↦ by
      rw [principalMinor_def, submatrix_mul _ _ _ id _ Function.bijective_id]
      simpa only [transpose_submatrix, transpose_transpose] using
        det_mul_transpose_nonneg (Zᵀ.submatrix (Subtype.val : s → n) id))
      (zero_le_one : (0 : R) ≤ 1)

end Matrix
