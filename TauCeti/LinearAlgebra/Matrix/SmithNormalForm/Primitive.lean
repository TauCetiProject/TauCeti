/-
Copyright (c) 2026 The Tau Ceti contributors, Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
public import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int
import TauCeti.Algebra.Module.Primitive.Matrix

/-!
# The Smith form of a primitive two-by-two integer matrix

A primitive integral matrix of nonzero determinant is in the special-linear double coset of the
diagonal matrix with entries its determinant and one.
-/

public section

open scoped MatrixGroups

/-- A primitive nonsingular two-by-two integer matrix is special-linearly equivalent to
the diagonal matrix with entries its determinant and one, for either sign of the determinant. -/
theorem Matrix.exists_SL_mul_diagonal_det_one_mul_of_isPrimitive (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : A.det ≠ 0) (hA : TauCeti.IsPrimitive A) :
    ∃ g δ : SL(2, ℤ), g.val * (FixedDetMatrix.diagonal A.det 1 (mul_one _)).val * δ.val = A := by
  let D := FixedDetMatrix.diagonal A.det 1 (mul_one _)
  apply Matrix.exists_SL_mul_mul_eq_of_det_eq_of_dvd_iff (D.property.trans_ne hdet) D.property.symm
  intro e
  constructor
  · intro h i j
    exact (isUnit_iff_dvd_one.mpr (by simpa [D] using h 1 1)).dvd
  · intro h i j
    apply IsUnit.dvd (Int.isUnit_iff_natAbs_eq.mpr ?_)
    exact hA.eq_one_of_natCast_dvd_entries fun i j ↦ by
      simpa only [Int.natCast_natAbs, abs_dvd] using h i j
