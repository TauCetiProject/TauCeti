/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Gram.Basic
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import TauCeti.LinearAlgebra.ExteriorPower.Plucker
import TauCeti.LinearAlgebra.Matrix.Determinant.AddSmulOne

/-!
# Positivity of Gram determinants

For a matrix `A` over a linearly ordered commutative ring and a set `B` of as many columns as there
are rows, `Matrix.det_submatrix_mul_transpose_pos_iff` says that the Gram determinant of the rows
of `A` restricted to `B` is positive exactly when the columns in `B` are linearly independent.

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

/-- For a set `B` of as many columns as there are rows, the Gram determinant of the rows of `A`
restricted to `B` is positive exactly when the columns in `B` are linearly independent. -/
theorem det_submatrix_mul_transpose_pos_iff [DecidableEq m] [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (A : Matrix m n R) {B : Finset n} (hB : B.card = Fintype.card m) :
    0 < (A.submatrix id (fun e : B ↦ (e : n)) *
        (A.submatrix id (fun e : B ↦ (e : n)))ᵀ).det ↔ LinearIndepOn R A.col (B : Set n) := by
  let r : m ≃ B := Fintype.equivOfCardEq (by simp [hB])
  -- Index the columns in `B` by the rows: linear independence of the rows and of the columns of
  -- the resulting square matrix agree.
  set C := A.submatrix id fun e : B ↦ (e : n)
  have hcol : (fun e : B ↦ A.col e) ∘ r = (C.submatrix id r).col := by
    funext i
    simp only [C, Function.comp_apply, col_submatrix_eq_comp, Function.comp_id]
  rw [← submatrix_mul_transpose_submatrix r C, ← transpose_submatrix, det_mul_transpose_pos_iff,
    ← linearIndependent_col_iff_row]
  exact linearIndependent_equiv' r hcol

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
