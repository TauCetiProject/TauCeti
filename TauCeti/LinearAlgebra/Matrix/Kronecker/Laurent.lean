/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
public import TauCeti.LinearAlgebra.Matrix.Laurent

/-!
# Kronecker products for finitely supported Laurent families

`Finsupp.laurentKronecker` convolves the coefficients of two Laurent families of matrices.
-/

public noncomputable section

open scoped Kronecker

namespace Finsupp

variable {R m n : Type*}

/-- Kronecker product of finitely supported Laurent families of matrices: the coefficient family
of the Kronecker product of the corresponding Laurent polynomial matrices. -/
def laurentKronecker {m' n' : Type*} [NonUnitalNonAssocSemiring R]
    (F : ℤ →₀ Matrix m n R) (G : ℤ →₀ Matrix m' n' R) : ℤ →₀ Matrix (m × m') (n × n') R :=
  laurentConv Matrix.kroneckerAddMonoidHom F G

theorem laurentKronecker_eq_laurentConv {m' n' : Type*} [NonUnitalNonAssocSemiring R]
    (F : ℤ →₀ Matrix m n R) (G : ℤ →₀ Matrix m' n' R) :
    F.laurentKronecker G = laurentConv Matrix.kroneckerAddMonoidHom F G := (rfl)

theorem laurentKronecker_def {m' n' : Type*} [NonUnitalNonAssocSemiring R]
    (F : ℤ →₀ Matrix m n R) (G : ℤ →₀ Matrix m' n' R) :
    F.laurentKronecker G =
      F.sum fun i A ↦ G.sum fun j B ↦ single (i + j) (A ⊗ₖ B) := by
  simp only [laurentKronecker, laurentConv_def, Matrix.kroneckerAddMonoidHom_apply]

/-- Formula for the degree-`k` matrix coefficient of the Laurent Kronecker product. -/
theorem laurentKronecker_apply {m' n' : Type*} [NonUnitalNonAssocSemiring R]
    (F : ℤ →₀ Matrix m n R) (G : ℤ →₀ Matrix m' n' R) (k : ℤ) :
    F.laurentKronecker G k = ∑ i ∈ F.support, F i ⊗ₖ G (k - i) := by
  simpa only [laurentKronecker, Matrix.kroneckerAddMonoidHom_apply] using
    laurentConv_apply Matrix.kroneckerAddMonoidHom F G k

/-- The Laurent Kronecker product of two Laurent monomials is a Laurent monomial. -/
@[simp] theorem laurentKronecker_single_single {m' n' : Type*} [NonUnitalNonAssocSemiring R]
    (i j : ℤ) (A : Matrix m n R) (B : Matrix m' n' R) :
    (single i A).laurentKronecker (single j B) = single (i + j) (A ⊗ₖ B) := by
  simpa only [laurentKronecker, Matrix.kroneckerAddMonoidHom_apply] using
    laurentConv_single_single Matrix.kroneckerAddMonoidHom i j A B

/-- Laurent Kronecker product with `0` on the left vanishes. -/
@[simp] theorem zero_laurentKronecker {m' n' : Type*} [NonUnitalNonAssocSemiring R]
    (G : ℤ →₀ Matrix m' n' R) :
    (0 : ℤ →₀ Matrix m n R).laurentKronecker G = 0 :=
  zero_laurentConv _ G

/-- Laurent Kronecker product with `0` on the right vanishes. -/
@[simp] theorem laurentKronecker_zero {m' n' : Type*} [NonUnitalNonAssocSemiring R]
    (F : ℤ →₀ Matrix m n R) :
    F.laurentKronecker (0 : ℤ →₀ Matrix m' n' R) = 0 :=
  laurentConv_zero _ F

/-- The Laurent Kronecker product distributes over addition on the right. -/
theorem laurentKronecker_add {m' n' : Type*} [NonUnitalNonAssocSemiring R]
    (F : ℤ →₀ Matrix m n R) (G H : ℤ →₀ Matrix m' n' R) :
    F.laurentKronecker (G + H) = F.laurentKronecker G + F.laurentKronecker H :=
  laurentConv_add _ F G H

/-- The Laurent Kronecker product distributes over addition on the left. -/
theorem add_laurentKronecker {m' n' : Type*} [NonUnitalNonAssocSemiring R]
    (F G : ℤ →₀ Matrix m n R) (H : ℤ →₀ Matrix m' n' R) :
    (F + G).laurentKronecker H = F.laurentKronecker H + G.laurentKronecker H :=
  add_laurentConv _ F G H

/-- Left scalar multiplication commutes with the Laurent Kronecker product. -/
theorem smul_laurentKronecker {α m' n' : Type*} [NonUnitalNonAssocSemiring R]
    [Monoid α] [DistribMulAction α R] [IsScalarTower α R R] (c : α)
    (F : ℤ →₀ Matrix m n R) (G : ℤ →₀ Matrix m' n' R) :
    (c • F).laurentKronecker G = c • F.laurentKronecker G := by
  ext k ⟨i, i'⟩ ⟨j, j'⟩
  simp only [laurentKronecker_apply, smul_apply, Matrix.sum_apply, Matrix.smul_apply,
    Finset.smul_sum]
  refine (Finset.sum_subset Finsupp.support_smul fun d _ hd₂ ↦ ?_).trans ?_
  · rw [← smul_apply, Finsupp.notMem_support_iff.mp hd₂, Matrix.zero_kronecker, Matrix.zero_apply]
  · exact Finset.sum_congr rfl fun d _ ↦ by simp [smul_mul_assoc]

/-- Right scalar multiplication commutes with the Laurent Kronecker product. -/
theorem laurentKronecker_smul {α m' n' : Type*} [NonUnitalNonAssocSemiring R]
    [Monoid α] [DistribMulAction α R] [SMulCommClass α R R] (c : α)
    (F : ℤ →₀ Matrix m n R) (G : ℤ →₀ Matrix m' n' R) :
    F.laurentKronecker (c • G) = c • F.laurentKronecker G := by
  ext k ⟨i, i'⟩ ⟨j, j'⟩
  simp only [laurentKronecker_apply, smul_apply, Matrix.sum_apply, Matrix.smul_apply,
    Finset.smul_sum, Matrix.kronecker_smul]

/-- Mixed-product law for Laurent matrix convolution and Laurent Kronecker product. -/
theorem laurentMatrixMul_kronecker_laurentMatrixMul {m' n' l l' : Type*}
    [CommSemiring R] [Fintype n] [Fintype n']
    (F₁ : ℤ →₀ Matrix m n R) (G₁ : ℤ →₀ Matrix m' n' R)
    (F₂ : ℤ →₀ Matrix n l R) (G₂ : ℤ →₀ Matrix n' l' R) :
    (F₁.laurentMatrixMul F₂).laurentKronecker (G₁.laurentMatrixMul G₂) =
      (F₁.laurentKronecker G₁).laurentMatrixMul (F₂.laurentKronecker G₂) := by
  induction F₁ using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [add_laurentKronecker, add_laurentMatrixMul, ha, hb]
  | single i₁ A₁ =>
    induction G₁ using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [laurentKronecker_add, add_laurentMatrixMul, ha, hb]
    | single j₁ B₁ =>
      induction F₂ using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb =>
        simp only [add_laurentKronecker, laurentMatrixMul_add, ha, hb]
      | single i₂ A₂ =>
        induction G₂ using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb =>
          simp only [laurentKronecker_add, laurentMatrixMul_add, ha, hb]
        | single j₂ B₂ =>
          simp only [laurentKronecker_single_single, laurentMatrixMul_single_single,
            Matrix.mul_kronecker_mul, add_add_add_comm]

end Finsupp
