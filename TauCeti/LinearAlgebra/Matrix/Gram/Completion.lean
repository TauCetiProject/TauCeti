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

The same normal equation gives vectors in the column space of `B` with prescribed products with
its columns: `Matrix.exists_conjTranspose_mul_eq_and_map_eq` finds `η` with `ηᴴ * B = w`, and
follows `η` along a ring homomorphism commuting with `star`. This is the step "two lifts differ
by a rational row" of RemainingAndMainTermsOfSecondMoments §5.1 (method): products over the
finite adeles with the columns of `B s` come from a rational row `η`, and `η` lies in the lattice
spanned by the columns of `B s`.

## Attribution

`Matrix.exists_conjTranspose_mul_eq_and_map_eq` is adapted from the proof of
`New.Filling.exists_conjTranspose_mul_eq_of_row_mem` in
`src/New/Spanning/RemainingTerms/FrameParts.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, Copyright
2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean); there the target is the
finite adeles of a CM field and `s` is integral.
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

/-- Let the columns of `B` have an invertible Gram matrix `Bᴴ * B`, and let `w` be a matrix of
prescribed products. Then some matrix `η` has the products `ηᴴ * B = w` with the columns of `B`.
If `f` is a ring homomorphism commuting with `star` and `w` maps under `f` to the products
`(B s)ᴴ B` of the columns of `B s`, for some matrix `s` over the target, then `η` can be taken
with `η` mapping to `B s` under `f`. -/
theorem exists_conjTranspose_mul_eq_and_map_eq {ι ν κ R S : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ν] [CommRing R] [StarRing R] [Semiring S] [StarRing S] {B : Matrix ν ι R}
    (hB : IsUnit (Bᴴ * B).det) (w : Matrix κ ι R) {f : R →+* S}
    (hf : ∀ a, f (star a) = star (f a)) {s : Matrix ι κ S}
    (hw : w.map f = (B.map f * s)ᴴ * B.map f) :
    ∃ η : Matrix ν κ R, ηᴴ * B = w ∧ η.map f = B.map f * s := by
  -- The matrix `η = B (Bᴴ B)⁻¹ wᴴ` lies in the column space of `B` and has the products `w`.
  refine ⟨B * (Bᴴ * B)⁻¹ * wᴴ, ?_, ?_⟩
  · simp [conjTranspose_nonsing_inv, Matrix.mul_assoc, nonsing_inv_mul _ hB]
  · have hG : ((Bᴴ * B)⁻¹).map f * ((B.map f)ᴴ * B.map f) = 1 := by
      rw [← conjTranspose_map f hf, ← Matrix.map_mul, ← Matrix.map_mul, nonsing_inv_mul _ hB,
        Matrix.map_one f f.map_zero f.map_one]
    calc (B * (Bᴴ * B)⁻¹ * wᴴ).map f
        = B.map f * (((Bᴴ * B)⁻¹).map f * ((B.map f)ᴴ * B.map f)) * s := by
          rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map f hf, hw]
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = B.map f * s := by rw [hG, Matrix.mul_one]

end Matrix
