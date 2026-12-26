/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.PEquiv
public import TauCeti.LinearAlgebra.Matrix.Bilinear
public import TauCeti.Data.Finsupp.Laurent
public import TauCeti.Data.Matrix.Basic

/-!
# Matrix multiplication for finitely supported Laurent families

`Finsupp.laurentMatrixMul` convolves the coefficients of two Laurent families of matrices.
It is compatible with scalar multiplication and with reindexing of rows and columns.
`Equiv.laurentReindexMatrix` is the degree-zero permutation family that reindexes rows under
left convolution.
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
    [DistribSMul α R] [IsScalarTower α R R] (c : α)
    (F : ℤ →₀ Matrix m n R) (G : ℤ →₀ Matrix n l R) :
    (c • F).laurentMatrixMul G = c • F.laurentMatrixMul G := by
  rw [laurentMatrixMul_eq_laurentConv, laurentMatrixMul_eq_laurentConv]
  refine smul_laurentConv _ c (fun A B ↦ ?_) F G
  simp only [Matrix.mulAddMonoidHom_apply]
  exact Matrix.ext fun i j ↦ smul_dotProduct c (A i) (fun k ↦ B k j)

/-- Right scalar multiplication commutes with Laurent matrix convolution. -/
theorem laurentMatrixMul_smul {α : Type*} [NonUnitalNonAssocSemiring R] [Fintype n]
    [DistribSMul α R] [SMulCommClass α R R] (c : α)
    (F : ℤ →₀ Matrix m n R) (G : ℤ →₀ Matrix n l R) :
    F.laurentMatrixMul (c • G) = c • F.laurentMatrixMul G := by
  rw [laurentMatrixMul_eq_laurentConv, laurentMatrixMul_eq_laurentConv]
  refine laurentConv_smul _ c (fun A B ↦ ?_) F G
  simp only [Matrix.mulAddMonoidHom_apply]
  exact Matrix.ext fun i j ↦ dotProduct_smul c (A i) (fun k ↦ B k j)

variable {K : Type*}

/-- Reindexing each coefficient commutes with Laurent matrix multiplication when the two
factors use the same equivalence on their shared index. -/
theorem mapRange_reindex_laurentMatrixMul [NonUnitalNonAssocSemiring K]
    {l m n l' m' n' : Type*} [Fintype m] [Fintype m']
    (e₁ : l ≃ l') (e₂ : m ≃ m') (e₃ : n ≃ n')
    (F : ℤ →₀ Matrix l m K) (G : ℤ →₀ Matrix m n K) :
    (F.laurentMatrixMul G).mapRange (Matrix.reindex e₁ e₃) (by rfl) =
      (F.mapRange (Matrix.reindex e₁ e₂) (by rfl)).laurentMatrixMul
        (G.mapRange (Matrix.reindex e₂ e₃) (by rfl)) := by
  ext k i j
  simp only [mapRange_apply, laurentMatrixMul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.sum_apply, support_mapRange_of_injective _ _ (Matrix.reindex e₁ e₂).injective,
    Matrix.submatrix_mul_equiv]

end Finsupp

namespace Equiv

open Matrix

variable {K m n l : Type*}

/-- The Laurent matrix that reindexes rows along `e` by left multiplication. Its degree-zero
coefficient is the matrix of `e.symm`, with target indices as rows and source indices as columns. -/
def laurentReindexMatrix [Zero K] [One K] [DecidableEq m] (e : m ≃ n) :
    ℤ →₀ Matrix n m K :=
  Finsupp.single 0 e.symm.toPEquiv.toMatrix

theorem laurentReindexMatrix_eq_single [Zero K] [One K] [DecidableEq m] (e : m ≃ n) :
    e.laurentReindexMatrix (K := K) = Finsupp.single 0 e.symm.toPEquiv.toMatrix := (rfl)

/-- The degree-zero coefficient is the matrix of the equivalence. -/
@[simp] theorem laurentReindexMatrix_apply_zero [Zero K] [One K] [DecidableEq m] (e : m ≃ n) :
    e.laurentReindexMatrix (K := K) 0 = e.symm.toPEquiv.toMatrix := by
  simp [laurentReindexMatrix]

/-- The equivalence matrix family vanishes in every nonzero degree. -/
@[simp] theorem laurentReindexMatrix_apply_of_ne_zero [Zero K] [One K] [DecidableEq m] (e : m ≃ n)
    {k : ℤ} (hk : k ≠ 0) : e.laurentReindexMatrix (K := K) k = 0 := by
  simp [laurentReindexMatrix, hk]

/-- The identity equivalence gives the identity matrix in degree zero. -/
@[simp] theorem laurentReindexMatrix_refl [Zero K] [One K] [DecidableEq m] :
    laurentReindexMatrix (K := K) (Equiv.refl m) = Finsupp.single 0 1 := by
  simp [laurentReindexMatrix, Equiv.toPEquiv_refl]

/-- Composition of Laurent families of equivalence matrices follows composition of equivalences. -/
@[simp] theorem laurentReindexMatrix_laurentMatrixMul_laurentReindexMatrix [NonAssocSemiring K]
    [Fintype n] [DecidableEq m] [DecidableEq n] (e₁ : m ≃ n) (e₂ : n ≃ l) :
    (laurentReindexMatrix (K := K) e₂).laurentMatrixMul (laurentReindexMatrix e₁) =
      laurentReindexMatrix (e₁.trans e₂) := by
  rw [laurentReindexMatrix, laurentReindexMatrix, laurentReindexMatrix,
    Finsupp.laurentMatrixMul_single_single, add_zero, ← PEquiv.toMatrix_trans,
    ← Equiv.toPEquiv_trans]
  -- The inverse of a composite reverses the order of the equivalences.
  rfl

/-- Multiplication by the equivalence matrix reindexes a Laurent matrix family. -/
theorem laurentReindexMatrix_laurentMatrixMul [NonAssocSemiring K] {m₁ n₁ m₂ n₂ : Type*}
    [Fintype n₁] [Fintype m₂] [DecidableEq n₁] [DecidableEq m₁]
    (e₁ : m₁ ≃ m₂) (e₂ : n₁ ≃ n₂) (F : ℤ →₀ Matrix n₁ m₁ K) :
    (laurentReindexMatrix (K := K) e₂).laurentMatrixMul F =
      (F.mapRange (Matrix.reindex e₂ e₁) (by rfl)).laurentMatrixMul
        (laurentReindexMatrix e₁) := by
  induction F using Finsupp.induction_linear with
  | zero => simp [Finsupp.mapRange_zero]
  | add F₁ F₂ h₁ h₂ =>
    rw [Finsupp.laurentMatrixMul_add,
      Finsupp.mapRange_add (fun _ _ ↦ by ext i j; rfl),
      Finsupp.add_laurentMatrixMul, h₁, h₂]
  | single k M =>
    rw [Finsupp.mapRange_single]
    simp only [laurentReindexMatrix, Finsupp.laurentMatrixMul_single_single,
      zero_add, add_zero, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    simp [Matrix.reindex_apply, Matrix.submatrix_submatrix]

end Equiv
