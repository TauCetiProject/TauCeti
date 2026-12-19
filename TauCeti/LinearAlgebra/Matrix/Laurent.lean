/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import TauCeti.Data.Finsupp.Laurent

/-!
# Matrix multiplication for finitely supported Laurent families

`Finsupp.laurentMatrixMul` convolves the coefficients of two Laurent families of matrices.
-/

public noncomputable section

namespace Finsupp

variable {R m n l : Type*}

private def laurentMulPairing [NonUnitalNonAssocSemiring R] [Fintype n] :
    Matrix m n R →+ Matrix n l R →+ Matrix m l R where
  toFun A := { toFun := fun B ↦ A * B
               map_zero' := Matrix.mul_zero A
               map_add' := Matrix.mul_add A }
  map_zero' := AddMonoidHom.ext fun B ↦ Matrix.zero_mul B
  map_add' A B := AddMonoidHom.ext fun C ↦ Matrix.add_mul A B C

@[simp] private theorem laurentMulPairing_apply [NonUnitalNonAssocSemiring R] [Fintype n]
    (A : Matrix m n R) (B : Matrix n l R) : laurentMulPairing A B = A * B := (rfl)

/-- Convolution of finitely supported Laurent families of matrices: the coefficient family of the
product of the corresponding Laurent polynomial matrices. -/
def laurentMatrixMul [NonUnitalNonAssocSemiring R] [Fintype n]
    (F : ℤ →₀ Matrix m n R) (G : ℤ →₀ Matrix n l R) : ℤ →₀ Matrix m l R :=
  laurentConv laurentMulPairing F G

theorem laurentMatrixMul_def [NonUnitalNonAssocSemiring R] [Fintype n]
    (F : ℤ →₀ Matrix m n R) (G : ℤ →₀ Matrix n l R) :
    F.laurentMatrixMul G =
      F.sum fun i A ↦ G.sum fun j B ↦ single (i + j) (A * B) := by
  simp only [laurentMatrixMul, laurentConv_def, laurentMulPairing_apply]

/-- Formula for the degree-`k` coefficient of the convolution `F.laurentMatrixMul G`. -/
theorem laurentMatrixMul_apply [NonUnitalNonAssocSemiring R] [Fintype n]
    (F : ℤ →₀ Matrix m n R) (G : ℤ →₀ Matrix n l R) (k : ℤ) :
    F.laurentMatrixMul G k = ∑ i ∈ F.support, F i * G (k - i) := by
  simpa only [laurentMatrixMul, laurentMulPairing_apply] using
    laurentConv_apply laurentMulPairing F G k

/-- The Laurent convolution of two Laurent monomials is a Laurent monomial. -/
@[simp] theorem laurentMatrixMul_single_single [NonUnitalNonAssocSemiring R] [Fintype n]
    (i j : ℤ) (A : Matrix m n R) (B : Matrix n l R) :
    (single i A).laurentMatrixMul (single j B) = single (i + j) (A * B) := by
  simpa only [laurentMatrixMul, laurentMulPairing_apply] using
    laurentConv_single_single laurentMulPairing i j A B

/-- Laurent convolution with `0` on the left vanishes. -/
@[simp] theorem zero_laurentMatrixMul [NonUnitalNonAssocSemiring R] [Fintype n]
    (G : ℤ →₀ Matrix n l R) :
    (0 : ℤ →₀ Matrix m n R).laurentMatrixMul G = 0 :=
  zero_laurentConv _ G

/-- Laurent convolution with `0` on the right vanishes. -/
@[simp] theorem laurentMatrixMul_zero [NonUnitalNonAssocSemiring R] [Fintype n]
    (F : ℤ →₀ Matrix m n R) :
    F.laurentMatrixMul (0 : ℤ →₀ Matrix n l R) = 0 :=
  laurentConv_zero _ F

/-- Laurent convolution distributes over addition on the right. -/
theorem laurentMatrixMul_add [NonUnitalNonAssocSemiring R] [Fintype n]
    (F : ℤ →₀ Matrix m n R) (G H : ℤ →₀ Matrix n l R) :
    F.laurentMatrixMul (G + H) = F.laurentMatrixMul G + F.laurentMatrixMul H :=
  laurentConv_add _ F G H

/-- Laurent convolution distributes over addition on the left. -/
theorem add_laurentMatrixMul [NonUnitalNonAssocSemiring R] [Fintype n]
    (F G : ℤ →₀ Matrix m n R) (H : ℤ →₀ Matrix n l R) :
    (F + G).laurentMatrixMul H = F.laurentMatrixMul H + G.laurentMatrixMul H :=
  add_laurentConv _ F G H

/-- Laurent convolution is associative. -/
theorem laurentMatrixMul_assoc {p : Type*} [NonUnitalSemiring R] [Fintype n] [Fintype l]
    (F : ℤ →₀ Matrix m n R) (G : ℤ →₀ Matrix n l R) (H : ℤ →₀ Matrix l p R) :
    (F.laurentMatrixMul G).laurentMatrixMul H = F.laurentMatrixMul (G.laurentMatrixMul H) :=
  laurentConv_assoc laurentMulPairing laurentMulPairing laurentMulPairing laurentMulPairing
    (by intros; simp only [laurentMulPairing_apply, Matrix.mul_assoc]) F G H

/-- The family `single 0 1` is a right unit for Laurent convolution. -/
@[simp] theorem laurentMatrixMul_single_zero_one [NonAssocSemiring R] [Fintype n] [DecidableEq n]
    (F : ℤ →₀ Matrix m n R) : F.laurentMatrixMul (single 0 1) = F :=
  laurentConv_single_zero_right laurentMulPairing 1 (by intro A; simp) F

/-- The family `single 0 1` is a left unit for Laurent convolution. -/
@[simp] theorem single_zero_one_laurentMatrixMul [NonAssocSemiring R] [Fintype m] [DecidableEq m]
    (F : ℤ →₀ Matrix m n R) : (single 0 1).laurentMatrixMul F = F :=
  single_zero_laurentConv laurentMulPairing 1 (by intro A; simp) F

end Finsupp
