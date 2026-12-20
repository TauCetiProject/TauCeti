/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.Basic
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Characteristic matrices over the rational function field

Over a field, the characteristic matrix is invertible over the rational function field.
Multiplying on either side preserves nonvanishing of the determinant.
-/

public section

open Polynomial

namespace Matrix

variable {K n : Type*} [Field K] [DecidableEq n]

/-- Left multiplication by a characteristic matrix preserves a nonzero determinant over K(X). -/
theorem det_map_charmatrix_mul_ne_zero [Fintype n] (B : Matrix n n K) {M : Matrix n n K[X]}
    (hM : M.det ≠ 0) :
    ((charmatrix B * M).map (algebraMap K[X] (RatFunc K))).det ≠ 0 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, det_mul, ← Matrix.charpoly]
  exact RatFunc.algebraMap_ne_zero (mul_ne_zero B.charpoly_monic.ne_zero hM)

/-- Right multiplication by a characteristic matrix preserves a nonzero determinant over K(X). -/
theorem det_map_mul_charmatrix_ne_zero [Fintype n] (B : Matrix n n K) {M : Matrix n n K[X]}
    (hM : M.det ≠ 0) :
    ((M * charmatrix B).map (algebraMap K[X] (RatFunc K))).det ≠ 0 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, det_mul, ← Matrix.charpoly]
  exact RatFunc.algebraMap_ne_zero (mul_ne_zero hM B.charpoly_monic.ne_zero)

/-- The rational characteristic matrix `X I - B` is invertible over `K(X)`. -/
theorem isUnit_charmatrix_map_ratFunc [Fintype n] (B : Matrix n n K) :
    IsUnit ((charmatrix B).map (algebraMap K[X] (RatFunc K))) := by
  rw [isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← Matrix.charpoly]
  exact (RatFunc.algebraMap_ne_zero B.charpoly_monic.ne_zero).isUnit

end Matrix
