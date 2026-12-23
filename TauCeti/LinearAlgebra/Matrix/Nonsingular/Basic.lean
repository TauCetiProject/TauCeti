/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Nonsingular matrix products

If `M * J = c • 1` for a left-regular scalar `c`, then `M` is injective on vectors, even though it
need not be invertible: `c • 1` is right-regular, hence so is `M`, and for square matrices over a
commutative semiring with cancellative addition right and left regularity agree. If a matrix
product is nonsingular, the columns of the right factor are linearly independent; this applies
in particular to a nonsingular Gram matrix. A right inverse cancels on the left of any product:
if `A * B = 1`, then `A * (B * C) = C`.

## Main results

* `Matrix.mulVec_injective_of_mul_eq_smul_one`: `M * J = c • 1` with `c` left-regular forces
  `M.mulVec` to be injective.
* `Matrix.Nonsingular.linearIndependent_col_of_mul`: the right factor of a nonsingular matrix
  product has linearly independent columns.
* `Matrix.mul_mul_cancel_left_of_mul_eq_one`: `A * B = 1` gives `A * (B * C) = C`.
-/

public section

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R] [IsCancelAdd R]

/-- If `M * J = c • 1` for a left-regular scalar `c`, then multiplication of vectors by `M` is
injective. -/
theorem mulVec_injective_of_mul_eq_smul_one {c : R} (hc : IsLeftRegular c) {M J : Matrix n n R}
    (h : M * J = c • (1 : Matrix n n R)) : Function.Injective M.mulVec := by
  rw [← isLeftRegular_iff_mulVec_injective, isLeftRegular_iff_isRightRegular]
  refine IsRightRegular.of_mul (a := J) fun X Y hXY ↦ ext fun i j ↦ hc ?_
  simpa [h, mul_comm c] using congr_fun₂ hXY i j

/-- If a product of two rectangular matrices is nonsingular, the right factor has linearly
independent columns. In particular, this applies to `Cᴴ * J * C` with right factor `C`. -/
theorem Nonsingular.linearIndependent_col_of_mul {m : Type*} [Fintype m]
    {A : Matrix n m R} {B : Matrix m n R} (h : (A * B).Nonsingular) :
    LinearIndependent R B.col := by
  rw [← mulVec_injective_iff]
  have hinj := mulVec_injective_iff.mpr h.linearIndependent_col
  exact fun x y hxy ↦ hinj (by simp only [← mulVec_mulVec, hxy])

/-- If `A * B = 1`, then `A * (B * C) = C`, for rectangular `A`, `B` and `C`. -/
theorem mul_mul_cancel_left_of_mul_eq_one {S : Type*} [Semiring S] {l m k : Type*} [Fintype l]
    [DecidableEq l] [Fintype m] {A : Matrix l m S} {B : Matrix m l S} (h : A * B = 1)
    (C : Matrix l k S) : A * (B * C) = C := by
  rw [← Matrix.mul_assoc, h, Matrix.one_mul]

end Matrix
