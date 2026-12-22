/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# The right-factor gauge shift at zero

Over a commutative ring, the zero evaluation of the shifted product
`(X I - c B) M` satisfies a relation with the value of `M (X I - B)`.
When `B` is invertible, the relation gives an explicit formula by conjugation.
-/

public section

open Polynomial

namespace Matrix

variable {K n : Type*} [CommRing K] [DecidableEq n]

/-- At zero, the value of `charmatrix (c • B) * M` times `B` equals `c • B` times the
value of `M * charmatrix B`. -/
theorem eval_zero_charmatrix_smul_mul_mul [Fintype n] (c : K) (M : Matrix n n K[X])
    (B : Matrix n n K) :
    (charmatrix (c • B) * M).map (eval 0) * B =
      c • (B * (M * charmatrix B).map (eval 0)) := by
  rw [← coe_evalRingHom 0, Matrix.map_mul, Matrix.map_mul, coe_evalRingHom,
    Matrix.map_eval_charmatrix, Matrix.map_eval_charmatrix]
  simp [Matrix.mul_assoc]

/-- For invertible `B`, evaluating `charmatrix (c • B) * M` at zero gives `c` times the
conjugate by `B` of the value of `M * charmatrix B` at zero. -/
theorem eval_zero_charmatrix_smul_mul [Fintype n] (c : K) (M : Matrix n n K[X])
    {B : Matrix n n K} (hB : IsUnit B) :
    (charmatrix (c • B) * M).map (eval 0) =
      c • (B * (M * charmatrix B).map (eval 0) * B⁻¹) := by
  have h := congrArg (· * B⁻¹) (eval_zero_charmatrix_smul_mul_mul c M B)
  simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv B ((isUnit_iff_isUnit_det B).mp hB),
    Matrix.mul_one, smul_mul_assoc] using h

end Matrix
