/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import TauCeti.Data.Finsupp.Laurent

/-!
# Matrix multiplication for finitely supported Laurent families

`Finsupp.laurentMatrixMul` convolves the coefficients of two Laurent families of matrices.
-/

public noncomputable section

namespace Finsupp

variable {R m n l : Type*}

/-- Convolution of finitely supported Laurent families of matrices: the coefficient family of the
product of the corresponding Laurent polynomial matrices. -/
def laurentMatrixMul [NonUnitalNonAssocSemiring R] [Fintype n]
    (F : ℤ →₀ Matrix m n R) (G : ℤ →₀ Matrix n l R) : ℤ →₀ Matrix m l R :=
  letI : IsScalarTower ℕ R R := ⟨fun n a b ↦ map_nsmul (AddMonoidHom.mulRight b) n a⟩
  laurentConv
    (LinearMap.toAddMonoidHom'.comp (mulLinearMap ℕ (A := R)).toAddMonoidHom) F G

theorem laurentMatrixMul_def [NonUnitalNonAssocSemiring R] [Fintype n]
    (F : ℤ →₀ Matrix m n R) (G : ℤ →₀ Matrix n l R) :
    letI : IsScalarTower ℕ R R := ⟨fun n a b ↦ map_nsmul (AddMonoidHom.mulRight b) n a⟩
    F.laurentMatrixMul G = laurentConv
      (LinearMap.toAddMonoidHom'.comp (mulLinearMap ℕ (A := R)).toAddMonoidHom) F G := (rfl)

/-- Formula for the degree-`k` coefficient of the convolution `F.laurentMatrixMul G`. -/
theorem laurentMatrixMul_apply [NonUnitalNonAssocSemiring R] [Fintype n]
    (F : ℤ →₀ Matrix m n R) (G : ℤ →₀ Matrix n l R) (k : ℤ) :
    F.laurentMatrixMul G k = ∑ i ∈ F.support, F i * G (k - i) :=
  laurentConv_apply _ F G k

/-- The Laurent convolution of two Laurent monomials is a Laurent monomial. -/
@[simp] theorem laurentMatrixMul_single_single [NonUnitalNonAssocSemiring R] [Fintype n]
    (i j : ℤ) (A : Matrix m n R) (B : Matrix n l R) :
    (single i A).laurentMatrixMul (single j B) = single (i + j) (A * B) :=
  laurentConv_single_single _ i j A B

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
  laurentConv_assoc _ _ _ _ Matrix.mul_assoc F G H

/-- The family `single 0 1` is a right unit for Laurent convolution. -/
@[simp] theorem laurentMatrixMul_single_zero_one [NonAssocSemiring R] [Fintype n] [DecidableEq n]
    (F : ℤ →₀ Matrix m n R) : F.laurentMatrixMul (single 0 1) = F := by
  induction F using induction_linear with
  | zero => exact zero_laurentMatrixMul _
  | add F₁ F₂ h₁ h₂ => rw [add_laurentMatrixMul, h₁, h₂]
  | single i A => rw [laurentMatrixMul_single_single, add_zero, Matrix.mul_one]

/-- The family `single 0 1` is a left unit for Laurent convolution. -/
@[simp] theorem single_zero_one_laurentMatrixMul [NonAssocSemiring R] [Fintype m] [DecidableEq m]
    (F : ℤ →₀ Matrix m n R) : (single 0 1).laurentMatrixMul F = F := by
  induction F using induction_linear with
  | zero => exact laurentMatrixMul_zero _
  | add F₁ F₂ h₁ h₂ => rw [laurentMatrixMul_add, h₁, h₂]
  | single i A => rw [laurentMatrixMul_single_single, zero_add, Matrix.one_mul]

end Finsupp
