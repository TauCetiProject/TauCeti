/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.SMulWithZero
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.LinearAlgebra.Matrix.Module
public import Mathlib.Algebra.Module.Submodule.Defs
public import TauCeti.LinearAlgebra.Matrix.Bilinear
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
  laurentConv Matrix.mulAddMonoidHom F G

theorem laurentMatrixMul_eq_laurentConv [NonUnitalNonAssocSemiring R] [Fintype n]
    (F : ℤ →₀ Matrix m n R) (G : ℤ →₀ Matrix n l R) :
    F.laurentMatrixMul G = laurentConv Matrix.mulAddMonoidHom F G := (rfl)

theorem laurentMatrixMul_def [NonUnitalNonAssocSemiring R] [Fintype n]
    (F : ℤ →₀ Matrix m n R) (G : ℤ →₀ Matrix n l R) :
    F.laurentMatrixMul G =
      F.sum fun i A ↦ G.sum fun j B ↦ single (i + j) (A * B) := by
  simp only [laurentMatrixMul, laurentConv_def, Matrix.mulAddMonoidHom_apply]

/-- Formula for the degree-`k` coefficient of the convolution `F.laurentMatrixMul G`. -/
theorem laurentMatrixMul_apply [NonUnitalNonAssocSemiring R] [Fintype n]
    (F : ℤ →₀ Matrix m n R) (G : ℤ →₀ Matrix n l R) (k : ℤ) :
    F.laurentMatrixMul G k = ∑ i ∈ F.support, F i * G (k - i) := by
  simpa only [laurentMatrixMul, Matrix.mulAddMonoidHom_apply] using
    laurentConv_apply Matrix.mulAddMonoidHom F G k

/-- The Laurent convolution of two Laurent monomials is a Laurent monomial. -/
@[simp] theorem laurentMatrixMul_single_single [NonUnitalNonAssocSemiring R] [Fintype n]
    (i j : ℤ) (A : Matrix m n R) (B : Matrix n l R) :
    (single i A).laurentMatrixMul (single j B) = single (i + j) (A * B) := by
  simpa only [laurentMatrixMul, Matrix.mulAddMonoidHom_apply] using
    laurentConv_single_single Matrix.mulAddMonoidHom i j A B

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
    (F.laurentMatrixMul G).laurentMatrixMul H = F.laurentMatrixMul (G.laurentMatrixMul H) := by
  unfold laurentMatrixMul
  apply laurentConv_assoc
  intros
  simp only [Matrix.mulAddMonoidHom_apply, Matrix.mul_assoc]

/-- The family `single 0 1` is a right unit for Laurent convolution. -/
@[simp] theorem laurentMatrixMul_single_zero_one [NonAssocSemiring R] [Fintype n] [DecidableEq n]
    (F : ℤ →₀ Matrix m n R) : F.laurentMatrixMul (single 0 1) = F :=
  laurentConv_single_zero_right _ 1 (fun A ↦ by simp) F

/-- The family `single 0 1` is a left unit for Laurent convolution. -/
@[simp] theorem single_zero_one_laurentMatrixMul [NonAssocSemiring R] [Fintype m] [DecidableEq m]
    (F : ℤ →₀ Matrix m n R) : (single 0 1).laurentMatrixMul F = F :=
  single_zero_laurentConv _ 1 (fun A ↦ by simp) F

/-- Left scalar multiplication commutes with Laurent matrix convolution. -/
theorem smul_laurentMatrixMul {α : Type*} [NonUnitalNonAssocSemiring R] [Fintype n]
    [Monoid α] [DistribMulAction α R] [IsScalarTower α R R] (c : α)
    (F : ℤ →₀ Matrix m n R) (G : ℤ →₀ Matrix n l R) :
    (c • F).laurentMatrixMul G = c • F.laurentMatrixMul G := by
  rw [laurentMatrixMul_eq_laurentConv, laurentMatrixMul_eq_laurentConv]
  exact smul_laurentConv _ c (fun a b ↦ by simp only [Matrix.mulAddMonoidHom_apply,
    Matrix.smul_mul]) F G

/-- Right scalar multiplication commutes with Laurent matrix convolution. -/
theorem laurentMatrixMul_smul {α : Type*} [NonUnitalNonAssocSemiring R] [Fintype n]
    [Monoid α] [DistribMulAction α R] [SMulCommClass α R R] (c : α)
    (F : ℤ →₀ Matrix m n R) (G : ℤ →₀ Matrix n l R) :
    F.laurentMatrixMul (c • G) = c • F.laurentMatrixMul G := by
  rw [laurentMatrixMul_eq_laurentConv, laurentMatrixMul_eq_laurentConv]
  exact laurentConv_smul _ c (fun a b ↦ by simp only [Matrix.mulAddMonoidHom_apply,
    Matrix.mul_smul]) F G

end Finsupp

namespace TauCeti

variable {K m n : Type*} [CommSemiring K] [Fintype m] [Fintype n]

/-- The submodule of finitely supported coefficients that intertwine the constant systems
`A` and `B` in each degree. -/
@[expose] def horizontalLaurentSubmodule (q : Kˣ) (A : Matrix n n K) (B : Matrix m m K) :
    Submodule K (ℤ →₀ Matrix m n K) where
  carrier := {F | ∀ k : ℤ, ((q ^ k : Kˣ) : K) • (F k * A) = B * F k}
  zero_mem' := by simp
  add_mem' {F G} hF hG k := by
    simp only [add_apply, Matrix.add_mul, Matrix.mul_add, smul_add, hF k, hG k]
  smul_mem' c F hF k := by
    simp only [smul_apply, Matrix.smul_mul, Matrix.mul_smul,
      smul_comm (((q ^ k : Kˣ) : K)) c, hF k]

/-- Membership in the Laurent submodule is the intertwining equation in every degree. -/
@[simp] theorem mem_horizontalLaurentSubmodule (q : Kˣ) (A : Matrix n n K) (B : Matrix m m K)
    (F : ℤ →₀ Matrix m n K) :
    F ∈ horizontalLaurentSubmodule q A B ↔
      ∀ k : ℤ, ((q ^ k : Kˣ) : K) • (F k * A) = B * F k := (Iff.rfl)

end TauCeti
