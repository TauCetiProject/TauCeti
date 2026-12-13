/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Completing the square in a rectangular Gram matrix

An affine family `B * X + C` with invertible direction Gram matrix splits into a
translated family in the column space of `B` and a constant orthogonal residual.
The resulting Gram identity reduces integrals over such a family to a square change
of variables on the parameter matrix `X`.
-/

public section

namespace Matrix

/-- Completing the square for a rectangular affine Gram matrix. The translation `D`
is the solution of the normal equation `(Bᴴ * B) * D = Bᴴ * C`. The residual `R`
contributes only the constant Gram matrix `Rᴴ * R`. -/
theorem conjTranspose_mul_self_mul_add_eq_add_of_isUnit_det {ι κ ν A : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ν] [CommRing A] [StarRing A]
    {B : Matrix ν ι A} (hB : IsUnit (Bᴴ * B).det) (C : Matrix ν κ A) (X : Matrix ι κ A) :
    let D := (Bᴴ * B)⁻¹ * (Bᴴ * C)
    let R := C - B * D
    (B * X + C)ᴴ * (B * X + C) =
      (X + D)ᴴ * (Bᴴ * B) * (X + D) + Rᴴ * R := by
  intro D R
  have hR : Bᴴ * R = 0 := by
    dsimp only [R, D]
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hB, sub_self]
  have hR' : Rᴴ * B = 0 := by simpa using congrArg conjTranspose hR
  have hsplit : B * X + C = B * (X + D) + R := by
    dsimp only [R]
    rw [Matrix.mul_add, add_assoc, add_sub_cancel]
  have h₁ : (B * (X + D))ᴴ * R = 0 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, hR, Matrix.mul_zero]
  have h₂ : Rᴴ * (B * (X + D)) = 0 := by
    rw [← Matrix.mul_assoc, hR', Matrix.zero_mul]
  let Y := B * (X + D)
  calc
    _ = (Y + R)ᴴ * (Y + R) := by rw [hsplit]
    _ = Yᴴ * Y + Rᴴ * R := by
      rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add Yᴴ, Matrix.mul_add Rᴴ,
        h₁, h₂, add_zero, zero_add]
    _ = _ := by
      dsimp only [Y]
      simp only [conjTranspose_mul, Matrix.mul_assoc]

end Matrix
