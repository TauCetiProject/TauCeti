/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CStarMatrix.Norm
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Block calculus, amplification, and operator norms for `CStarMatrix`

Rectangular block operations on `CStarMatrix m n A`: four-block matrices (`fromBlocks`,
`toBlocks₁₁`–`toBlocks₂₂`, `ext_iff_blocks`), row and column stacks (`fromRows`, `toRows₁`,
`toRows₂`, `fromCols`, `toCols₁`, `toCols₂`), block-diagonal direct sums (`blockSum`,
`blockSumNonUnitalStarAlgHom`, `inlNonUnitalStarAlgHom`, `inrNonUnitalStarAlgHom`), amplification
(`amplify`, `amplifyNonUnitalStarAlgHom`, `amplifyStarAlgHom`), operator-norm laws
(`norm_toBlocks₁₁_le`–`₂₂_le`, `norm_fromBlocks_le`, `norm_blockSum`, `norm_amplify`), and
`@[fun_prop]` continuity.

## Main declarations

* `CStarMatrix.fromBlocks`, `toBlocks₁₁`–`toBlocks₂₂`, `ext_iff_blocks`, `fromRows`, `toRows₁`,
  `toRows₂`, `fromCols`, `toCols₁`, `toCols₂`, `blockSum`, `amplify`,
  `blockSumNonUnitalStarAlgHom`, `inlNonUnitalStarAlgHom`, `inrNonUnitalStarAlgHom`,
  `amplifyNonUnitalStarAlgHom`, `amplifyStarAlgHom`, `norm_toBlocks₁₁_le`, `norm_fromBlocks_le`,
  `norm_blockSum`, `norm_inlNonUnitalStarAlgHom`, `isometry_inlNonUnitalStarAlgHom`,
  `norm_inrNonUnitalStarAlgHom`, `isometry_inrNonUnitalStarAlgHom`, `norm_amplify`,
  `Continuous.cstarMatrix_fromBlocks`–`Continuous.cstarMatrix_amplify`.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., §4.6 and §5.1; E. C. Lance, *Hilbert
  C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 4.
-/

public section

open scoped Matrix ComplexOrder

namespace CStarMatrix

section Blocks
variable {k l m n o p m₁ m₂ m₃ n₁ n₂ n₃ R A B : Type*}
/-- Build a four-block `CStarMatrix` from blocks of sizes `m × l`, `m × n`, `o × l`, and `o × n`. -/
def fromBlocks (M₁₁ : CStarMatrix m l A) (M₁₂ : CStarMatrix m n A) (M₂₁ : CStarMatrix o l A)
    (M₂₂ : CStarMatrix o n A) : CStarMatrix (m ⊕ o) (l ⊕ n) A :=
  ofMatrix (Matrix.fromBlocks (ofMatrix.symm M₁₁) (ofMatrix.symm M₁₂)
    (ofMatrix.symm M₂₁) (ofMatrix.symm M₂₂))
@[simp] theorem of_fromBlocks (M₁₁ : Matrix m l A) (M₁₂ : Matrix m n A)
    (M₂₁ : Matrix o l A) (M₂₂ : Matrix o n A) : ofMatrix (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂) =
      fromBlocks (ofMatrix M₁₁) (ofMatrix M₁₂) (ofMatrix M₂₁) (ofMatrix M₂₂) := (rfl)
section
variable (M N : CStarMatrix (m ⊕ o) (l ⊕ n) A)
/-- Extract the upper-left `m × l` block of `M : CStarMatrix (m ⊕ o) (l ⊕ n) A`. -/
def toBlocks₁₁ : CStarMatrix m l A := ofMatrix (ofMatrix.symm M).toBlocks₁₁
/-- Extract the upper-right `m × n` block of `M : CStarMatrix (m ⊕ o) (l ⊕ n) A`. -/
def toBlocks₁₂ : CStarMatrix m n A := ofMatrix (ofMatrix.symm M).toBlocks₁₂
/-- Extract the lower-left `o × l` block of `M : CStarMatrix (m ⊕ o) (l ⊕ n) A`. -/
def toBlocks₂₁ : CStarMatrix o l A := ofMatrix (ofMatrix.symm M).toBlocks₂₁
/-- Extract the lower-right `o × n` block of `M : CStarMatrix (m ⊕ o) (l ⊕ n) A`. -/
def toBlocks₂₂ : CStarMatrix o n A := ofMatrix (ofMatrix.symm M).toBlocks₂₂
@[simp] theorem ofMatrix_symm_toBlocks₁₁ :
    ofMatrix.symm M.toBlocks₁₁ = (ofMatrix.symm M).toBlocks₁₁ := (rfl)
@[simp] theorem ofMatrix_symm_toBlocks₁₂ :
    ofMatrix.symm M.toBlocks₁₂ = (ofMatrix.symm M).toBlocks₁₂ := (rfl)
@[simp] theorem ofMatrix_symm_toBlocks₂₁ :
    ofMatrix.symm M.toBlocks₂₁ = (ofMatrix.symm M).toBlocks₂₁ := (rfl)
@[simp] theorem ofMatrix_symm_toBlocks₂₂ :
    ofMatrix.symm M.toBlocks₂₂ = (ofMatrix.symm M).toBlocks₂₂ := (rfl)
@[simp] theorem toBlocks₁₁_apply (i : m) (j : l) : M.toBlocks₁₁ i j = M (.inl i) (.inl j) := (rfl)
@[simp] theorem toBlocks₁₂_apply (i : m) (j : n) : M.toBlocks₁₂ i j = M (.inl i) (.inr j) := (rfl)
@[simp] theorem toBlocks₂₁_apply (i : o) (j : l) : M.toBlocks₂₁ i j = M (.inr i) (.inl j) := (rfl)
@[simp] theorem toBlocks₂₂_apply (i : o) (j : n) : M.toBlocks₂₂ i j = M (.inr i) (.inr j) := (rfl)
/-- Reassembling the four extracted blocks of `M` recovers `M`. -/
@[simp] theorem fromBlocks_toBlocks :
    fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ = M :=
  ofMatrix.symm.injective <| by
    simp only [fromBlocks, Equiv.symm_apply_apply, ofMatrix_symm_toBlocks₁₁,
      ofMatrix_symm_toBlocks₁₂, ofMatrix_symm_toBlocks₂₁, ofMatrix_symm_toBlocks₂₂,
      Matrix.fromBlocks_toBlocks]
@[simp] theorem toBlocks₁₁_add [Add A] : (M + N).toBlocks₁₁ = M.toBlocks₁₁ + N.toBlocks₁₁ := (rfl)
@[simp] theorem toBlocks₁₂_add [Add A] : (M + N).toBlocks₁₂ = M.toBlocks₁₂ + N.toBlocks₁₂ := (rfl)
@[simp] theorem toBlocks₂₁_add [Add A] : (M + N).toBlocks₂₁ = M.toBlocks₂₁ + N.toBlocks₂₁ := (rfl)
@[simp] theorem toBlocks₂₂_add [Add A] : (M + N).toBlocks₂₂ = M.toBlocks₂₂ + N.toBlocks₂₂ := (rfl)
@[simp] theorem toBlocks₁₁_neg [Neg A] : (-M).toBlocks₁₁ = -M.toBlocks₁₁ := (rfl)
@[simp] theorem toBlocks₁₂_neg [Neg A] : (-M).toBlocks₁₂ = -M.toBlocks₁₂ := (rfl)
@[simp] theorem toBlocks₂₁_neg [Neg A] : (-M).toBlocks₂₁ = -M.toBlocks₂₁ := (rfl)
@[simp] theorem toBlocks₂₂_neg [Neg A] : (-M).toBlocks₂₂ = -M.toBlocks₂₂ := (rfl)
@[simp] theorem toBlocks₁₁_sub [Sub A] : (M - N).toBlocks₁₁ = M.toBlocks₁₁ - N.toBlocks₁₁ := (rfl)
@[simp] theorem toBlocks₁₂_sub [Sub A] : (M - N).toBlocks₁₂ = M.toBlocks₁₂ - N.toBlocks₁₂ := (rfl)
@[simp] theorem toBlocks₂₁_sub [Sub A] : (M - N).toBlocks₂₁ = M.toBlocks₂₁ - N.toBlocks₂₁ := (rfl)
@[simp] theorem toBlocks₂₂_sub [Sub A] : (M - N).toBlocks₂₂ = M.toBlocks₂₂ - N.toBlocks₂₂ := (rfl)
@[simp] theorem toBlocks₁₁_smul [SMul R A] (r : R) : (r • M).toBlocks₁₁ = r • M.toBlocks₁₁ := (rfl)
@[simp] theorem toBlocks₁₂_smul [SMul R A] (r : R) : (r • M).toBlocks₁₂ = r • M.toBlocks₁₂ := (rfl)
@[simp] theorem toBlocks₂₁_smul [SMul R A] (r : R) : (r • M).toBlocks₂₁ = r • M.toBlocks₂₁ := (rfl)
@[simp] theorem toBlocks₂₂_smul [SMul R A] (r : R) : (r • M).toBlocks₂₂ = r • M.toBlocks₂₂ := (rfl)
@[simp] theorem toBlocks₁₁_conjTranspose [Star A] :
    M.conjTranspose.toBlocks₁₁ = M.toBlocks₁₁.conjTranspose := (rfl)
@[simp] theorem toBlocks₁₂_conjTranspose [Star A] :
    M.conjTranspose.toBlocks₁₂ = M.toBlocks₂₁.conjTranspose := (rfl)
@[simp] theorem toBlocks₂₁_conjTranspose [Star A] :
    M.conjTranspose.toBlocks₂₁ = M.toBlocks₁₂.conjTranspose := (rfl)
@[simp] theorem toBlocks₂₂_conjTranspose [Star A] :
    M.conjTranspose.toBlocks₂₂ = M.toBlocks₂₂.conjTranspose := (rfl)
@[simp] theorem toBlocks₁₁_map (f : A → B) : (M.map f).toBlocks₁₁ = M.toBlocks₁₁.map f := (rfl)
@[simp] theorem toBlocks₁₂_map (f : A → B) : (M.map f).toBlocks₁₂ = M.toBlocks₁₂.map f := (rfl)
@[simp] theorem toBlocks₂₁_map (f : A → B) : (M.map f).toBlocks₂₁ = M.toBlocks₂₁.map f := (rfl)
@[simp] theorem toBlocks₂₂_map (f : A → B) : (M.map f).toBlocks₂₂ = M.toBlocks₂₂.map f := (rfl)
end
/-- Two four-block `CStarMatrix` values are equal iff all four extracted blocks are equal. -/
theorem ext_iff_blocks {M N : CStarMatrix (m ⊕ o) (l ⊕ n) A} :
    M = N ↔ M.toBlocks₁₁ = N.toBlocks₁₁ ∧ M.toBlocks₁₂ = N.toBlocks₁₂ ∧
      M.toBlocks₂₁ = N.toBlocks₂₁ ∧ M.toBlocks₂₂ = N.toBlocks₂₂ := by
  simp only [← ofMatrix.symm.injective.eq_iff, ofMatrix_symm_toBlocks₁₁,
    ofMatrix_symm_toBlocks₁₂, ofMatrix_symm_toBlocks₂₁, ofMatrix_symm_toBlocks₂₂]
  exact Matrix.ext_iff_blocks
section
variable (R : Type*) [Semiring R] [AddCommMonoid A] [Module R A]
  (M : CStarMatrix (m ⊕ o) (l ⊕ n) A)
/-- The upper-right block `toBlocks₁₂` equals the upper-left block after swapping columns. -/
theorem toBlocks₁₂_eq_toBlocks₁₁_reindexₗ :
    M.toBlocks₁₂ = (reindexₗ R A (.refl _) (.sumComm l n) M).toBlocks₁₁ := by
  apply ofMatrix.symm.injective
  rw [ofMatrix_symm_toBlocks₁₂, ofMatrix_symm_toBlocks₁₁, ofMatrix_symm_reindexₗ,
    Matrix.reindex_apply]
  ext i j
  simp [Matrix.toBlocks₁₂, Matrix.toBlocks₁₁, Matrix.submatrix_apply]
/-- The lower-left block `toBlocks₂₁` equals the upper-left block after swapping rows. -/
theorem toBlocks₂₁_eq_toBlocks₁₁_reindexₗ :
    M.toBlocks₂₁ = (reindexₗ R A (.sumComm m o) (.refl _) M).toBlocks₁₁ := by
  apply ofMatrix.symm.injective
  rw [ofMatrix_symm_toBlocks₂₁, ofMatrix_symm_toBlocks₁₁, ofMatrix_symm_reindexₗ,
    Matrix.reindex_apply]
  ext i j
  simp [Matrix.toBlocks₂₁, Matrix.toBlocks₁₁, Matrix.submatrix_apply]
/-- The lower-right block `toBlocks₂₂` equals the upper-left block after swapping rows and
columns. -/
theorem toBlocks₂₂_eq_toBlocks₁₁_reindexₗ :
    M.toBlocks₂₂ = (reindexₗ R A (.sumComm m o) (.sumComm l n) M).toBlocks₁₁ := by
  apply ofMatrix.symm.injective
  rw [ofMatrix_symm_toBlocks₂₂, ofMatrix_symm_toBlocks₁₁, ofMatrix_symm_reindexₗ,
    Matrix.reindex_apply]
  ext i j
  simp [Matrix.toBlocks₂₂, Matrix.toBlocks₁₁, Matrix.submatrix_apply]
end
section
variable [Zero A]
@[simp] theorem toBlocks₁₁_zero : (0 : CStarMatrix (m ⊕ o) (l ⊕ n) A).toBlocks₁₁ = 0 := (rfl)
@[simp] theorem toBlocks₁₂_zero : (0 : CStarMatrix (m ⊕ o) (l ⊕ n) A).toBlocks₁₂ = 0 := (rfl)
@[simp] theorem toBlocks₂₁_zero : (0 : CStarMatrix (m ⊕ o) (l ⊕ n) A).toBlocks₂₁ = 0 := (rfl)
@[simp] theorem toBlocks₂₂_zero : (0 : CStarMatrix (m ⊕ o) (l ⊕ n) A).toBlocks₂₂ = 0 := (rfl)
variable [DecidableEq l] [DecidableEq m] [One A]
@[simp] theorem toBlocks₁₁_one :
    (1 : CStarMatrix (l ⊕ m) (l ⊕ m) A).toBlocks₁₁ = 1 := by ext i j; simp [one_apply]
@[simp] theorem toBlocks₁₂_one : (1 : CStarMatrix (l ⊕ m) (l ⊕ m) A).toBlocks₁₂ = 0 := by ext; simp
@[simp] theorem toBlocks₂₁_one : (1 : CStarMatrix (l ⊕ m) (l ⊕ m) A).toBlocks₂₁ = 0 := by ext; simp
@[simp] theorem toBlocks₂₂_one :
    (1 : CStarMatrix (l ⊕ m) (l ⊕ m) A).toBlocks₂₂ = 1 := by ext i j; simp [one_apply]
end
section
variable [Star A] (M : CStarMatrix (m ⊕ n) (m ⊕ n) A)
@[simp] theorem toBlocks₁₁_star : (star M).toBlocks₁₁ = star M.toBlocks₁₁ := (rfl)
@[simp] theorem toBlocks₁₂_star : (star M).toBlocks₁₂ = M.toBlocks₂₁.conjTranspose := (rfl)
@[simp] theorem toBlocks₂₁_star : (star M).toBlocks₂₁ = M.toBlocks₁₂.conjTranspose := (rfl)
@[simp] theorem toBlocks₂₂_star : (star M).toBlocks₂₂ = star M.toBlocks₂₂ := (rfl)
end
section
variable (M₁₁ : CStarMatrix m l A) (M₁₂ : CStarMatrix m n A)
  (M₂₁ : CStarMatrix o l A) (M₂₂ : CStarMatrix o n A)
@[simp] theorem ofMatrix_symm_fromBlocks : ofMatrix.symm (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂) =
    Matrix.fromBlocks (ofMatrix.symm M₁₁) (ofMatrix.symm M₁₂)
      (ofMatrix.symm M₂₁) (ofMatrix.symm M₂₂) := (rfl)
@[simp] theorem toBlocks_fromBlocks₁₁ : (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).toBlocks₁₁ = M₁₁ := (rfl)
@[simp] theorem toBlocks_fromBlocks₁₂ : (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).toBlocks₁₂ = M₁₂ := (rfl)
@[simp] theorem toBlocks_fromBlocks₂₁ : (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).toBlocks₂₁ = M₂₁ := (rfl)
@[simp] theorem toBlocks_fromBlocks₂₂ : (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).toBlocks₂₂ = M₂₂ := (rfl)
@[simp] theorem fromBlocks_apply₁₁ (i : m) (j : l) :
    fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ (.inl i) (.inl j) = M₁₁ i j := (rfl)
@[simp] theorem fromBlocks_apply₁₂ (i : m) (j : n) :
    fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ (.inl i) (.inr j) = M₁₂ i j := (rfl)
@[simp] theorem fromBlocks_apply₂₁ (i : o) (j : l) :
    fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ (.inr i) (.inl j) = M₂₁ i j := (rfl)
@[simp] theorem fromBlocks_apply₂₂ (i : o) (j : n) :
    fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ (.inr i) (.inr j) = M₂₂ i j := (rfl)
@[simp] theorem fromBlocks_neg [Neg A] : -fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ =
    fromBlocks (-M₁₁) (-M₁₂) (-M₂₁) (-M₂₂) :=
  ofMatrix.symm.injective <| by
    simp only [ofMatrix_symm_neg, ofMatrix_symm_fromBlocks, Matrix.fromBlocks_neg]
@[simp] theorem fromBlocks_smul [SMul R A] (r : R) : r • fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ =
    fromBlocks (r • M₁₁) (r • M₁₂) (r • M₂₁) (r • M₂₂) :=
  ofMatrix.symm.injective <| by
    simp only [ofMatrix_symm_smul, ofMatrix_symm_fromBlocks, Matrix.fromBlocks_smul]
/-- Conjugate transpose of a four-block `CStarMatrix`. -/
@[simp] theorem fromBlocks_conjTranspose [Star A] : (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).conjTranspose =
    fromBlocks M₁₁.conjTranspose M₂₁.conjTranspose M₁₂.conjTranspose M₂₂.conjTranspose :=
  ofMatrix.symm.injective <| by
    simp only [ofMatrix_symm_conjTranspose, ofMatrix_symm_fromBlocks,
      Matrix.fromBlocks_conjTranspose]
@[simp] theorem map_fromBlocks (f : A → B) : (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).map f =
    fromBlocks (M₁₁.map f) (M₁₂.map f) (M₂₁.map f) (M₂₂.map f) :=
  ofMatrix.symm.injective <| by
    simp only [ofMatrix_symm_map, ofMatrix_symm_fromBlocks, Matrix.fromBlocks_map]
/-- Block-by-block multiplication of `CStarMatrix.fromBlocks`. -/
theorem fromBlocks_mul [Fintype l] [Fintype n] [AddCommMonoid A] [Mul A]
    (N₁₁ : CStarMatrix l k A) (N₁₂ : CStarMatrix l p A)
    (N₂₁ : CStarMatrix n k A) (N₂₂ : CStarMatrix n p A) :
    fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ * fromBlocks N₁₁ N₁₂ N₂₁ N₂₂ =
      fromBlocks (M₁₁ * N₁₁ + M₁₂ * N₂₁) (M₁₁ * N₁₂ + M₁₂ * N₂₂)
        (M₂₁ * N₁₁ + M₂₂ * N₂₁) (M₂₁ * N₁₂ + M₂₂ * N₂₂) := by
  ext (_ | _) (_ | _) <;> simp [mul_apply, Fintype.sum_sum_type]
end
@[simp] theorem fromBlocks_inj {M₁₁ N₁₁ : CStarMatrix m l A} {M₁₂ N₁₂ : CStarMatrix m n A}
    {M₂₁ N₂₁ : CStarMatrix o l A} {M₂₂ N₂₂ : CStarMatrix o n A} :
    fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ = fromBlocks N₁₁ N₁₂ N₂₁ N₂₂ ↔
      M₁₁ = N₁₁ ∧ M₁₂ = N₁₂ ∧ M₂₁ = N₂₁ ∧ M₂₂ = N₂₂ := by simp [ext_iff_blocks]
@[simp] theorem fromBlocks_zero [Zero A] :
    fromBlocks (0 : CStarMatrix m l A) 0 0 (0 : CStarMatrix o n A) = 0 :=
  ofMatrix.symm.injective <| by
    simp only [ofMatrix_symm_fromBlocks, ofMatrix_symm_zero, Matrix.fromBlocks_zero]
@[simp] theorem fromBlocks_eq_zero_iff [Zero A] {M₁₁ : CStarMatrix m l A} {M₁₂ : CStarMatrix m n A}
    {M₂₁ : CStarMatrix o l A} {M₂₂ : CStarMatrix o n A} :
    fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ = 0 ↔ M₁₁ = 0 ∧ M₁₂ = 0 ∧ M₂₁ = 0 ∧ M₂₂ = 0 := by
  rw [← fromBlocks_zero, fromBlocks_inj]
@[simp] theorem fromBlocks_one [DecidableEq l] [DecidableEq m] [Zero A] [One A] :
    fromBlocks (1 : CStarMatrix l l A) 0 0 (1 : CStarMatrix m m A) = 1 :=
  ofMatrix.symm.injective <| by
    simp only [ofMatrix_symm_fromBlocks, ofMatrix_symm_one, ofMatrix_symm_zero,
      Matrix.fromBlocks_one]
section
variable (M₁₁ N₁₁ : CStarMatrix m l A) (M₁₂ N₁₂ : CStarMatrix m n A)
  (M₂₁ N₂₁ : CStarMatrix o l A) (M₂₂ N₂₂ : CStarMatrix o n A)
@[simp] theorem fromBlocks_add [Add A] : fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ + fromBlocks N₁₁ N₁₂ N₂₁ N₂₂ =
    fromBlocks (M₁₁ + N₁₁) (M₁₂ + N₁₂) (M₂₁ + N₂₁) (M₂₂ + N₂₂) :=
  ofMatrix.symm.injective <| by
    simp only [ofMatrix_symm_add, ofMatrix_symm_fromBlocks, Matrix.fromBlocks_add]
@[simp] theorem fromBlocks_sub [Sub A] : fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ - fromBlocks N₁₁ N₁₂ N₂₁ N₂₂ =
    fromBlocks (M₁₁ - N₁₁) (M₁₂ - N₁₂) (M₂₁ - N₂₁) (M₂₂ - N₂₂) := by ext (_ | _) (_ | _) <;> rfl
end
/-- `star` of a square four-block `CStarMatrix`. -/
@[simp] theorem star_fromBlocks [Star A] (M₁₁ : CStarMatrix m m A) (M₁₂ : CStarMatrix m n A)
    (M₂₁ : CStarMatrix n m A) (M₂₂ : CStarMatrix n n A) : star (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂) =
      fromBlocks (star M₁₁) M₂₁.conjTranspose M₁₂.conjTranspose (star M₂₂) :=
  fromBlocks_conjTranspose M₁₁ M₁₂ M₂₁ M₂₂
section
variable (M₁ : CStarMatrix m l A) (M₂ : CStarMatrix o l A)
/-- Stack matrices of sizes `m × l` and `o × l` vertically into a `(m ⊕ o) × l` `CStarMatrix`. -/
def fromRows : CStarMatrix (m ⊕ o) l A :=
  ofMatrix (Matrix.fromRows (ofMatrix.symm M₁) (ofMatrix.symm M₂))
@[simp] theorem ofMatrix_symm_fromRows :
    ofMatrix.symm (fromRows M₁ M₂) = Matrix.fromRows (ofMatrix.symm M₁) (ofMatrix.symm M₂) := (rfl)
@[simp] theorem fromRows_apply_inl (i : m) (j : l) : fromRows M₁ M₂ (.inl i) j = M₁ i j := (rfl)
@[simp] theorem fromRows_apply_inr (i : o) (j : l) : fromRows M₁ M₂ (.inr i) j = M₂ i j := (rfl)
@[simp] theorem fromRows_neg [Neg A] : -fromRows M₁ M₂ = fromRows (-M₁) (-M₂) :=
  ofMatrix.symm.injective <| by
    simp only [ofMatrix_symm_neg, ofMatrix_symm_fromRows, Matrix.fromRows_neg]
@[simp] theorem map_fromRows (f : A → B) : (fromRows M₁ M₂).map f =
    fromRows (M₁.map f) (M₂.map f) :=
  ofMatrix.symm.injective <| by
    simp only [ofMatrix_symm_map, ofMatrix_symm_fromRows, Matrix.fromRows_map]
/-- Right-multiplication of a row-partitioned `CStarMatrix` acts on each row block. -/
@[simp] theorem fromRows_mul [Fintype l] [AddCommMonoid A] [Mul A] (N : CStarMatrix l n A) :
    fromRows M₁ M₂ * N = fromRows (M₁ * N) (M₂ * N) := by ext (_ | _) _ <;> simp [mul_apply]
end
section
variable (M N : CStarMatrix (m ⊕ o) l A)
/-- Extract the upper `m × l` row block of `M : CStarMatrix (m ⊕ o) l A`. -/
def toRows₁ : CStarMatrix m l A := ofMatrix (ofMatrix.symm M).toRows₁
/-- Extract the lower `o × l` row block of `M : CStarMatrix (m ⊕ o) l A`. -/
def toRows₂ : CStarMatrix o l A := ofMatrix (ofMatrix.symm M).toRows₂
@[simp] theorem ofMatrix_symm_toRows₁ : ofMatrix.symm M.toRows₁ = (ofMatrix.symm M).toRows₁ := (rfl)
@[simp] theorem ofMatrix_symm_toRows₂ : ofMatrix.symm M.toRows₂ = (ofMatrix.symm M).toRows₂ := (rfl)
@[simp] theorem toRows₁_apply (i : m) (j : l) : M.toRows₁ i j = M (.inl i) j := (rfl)
@[simp] theorem toRows₂_apply (i : o) (j : l) : M.toRows₂ i j = M (.inr i) j := (rfl)
@[simp] theorem toRows₁_fromRows (M₁ : CStarMatrix m l A) (M₂ : CStarMatrix o l A) :
    (fromRows M₁ M₂).toRows₁ = M₁ := (rfl)
@[simp] theorem toRows₂_fromRows (M₁ : CStarMatrix m l A) (M₂ : CStarMatrix o l A) :
    (fromRows M₁ M₂).toRows₂ = M₂ := (rfl)
@[simp] theorem toRows₁_zero [Zero A] : (0 : CStarMatrix (m ⊕ o) l A).toRows₁ = 0 := (rfl)
@[simp] theorem toRows₂_zero [Zero A] : (0 : CStarMatrix (m ⊕ o) l A).toRows₂ = 0 := (rfl)
@[simp] theorem toRows₁_add [Add A] : (M + N).toRows₁ = M.toRows₁ + N.toRows₁ := (rfl)
@[simp] theorem toRows₂_add [Add A] : (M + N).toRows₂ = M.toRows₂ + N.toRows₂ := (rfl)
@[simp] theorem toRows₁_neg [Neg A] : (-M).toRows₁ = -M.toRows₁ := (rfl)
@[simp] theorem toRows₂_neg [Neg A] : (-M).toRows₂ = -M.toRows₂ := (rfl)
@[simp] theorem toRows₁_sub [Sub A] : (M - N).toRows₁ = M.toRows₁ - N.toRows₁ := (rfl)
@[simp] theorem toRows₂_sub [Sub A] : (M - N).toRows₂ = M.toRows₂ - N.toRows₂ := (rfl)
@[simp] theorem toRows₁_smul [SMul R A] (r : R) : (r • M).toRows₁ = r • M.toRows₁ := (rfl)
@[simp] theorem toRows₂_smul [SMul R A] (r : R) : (r • M).toRows₂ = r • M.toRows₂ := (rfl)
@[simp] theorem toRows₁_map (f : A → B) : (M.map f).toRows₁ = M.toRows₁.map f := (rfl)
@[simp] theorem toRows₂_map (f : A → B) : (M.map f).toRows₂ = M.toRows₂.map f := (rfl)
/-- Reassembling the upper and lower row blocks of `M` recovers `M`. -/
@[simp] theorem fromRows_toRows : fromRows M.toRows₁ M.toRows₂ = M :=
  ofMatrix.symm.injective <| by
    simp only [ofMatrix_symm_fromRows, ofMatrix_symm_toRows₁, ofMatrix_symm_toRows₂,
      Matrix.fromRows_toRows]
end
@[simp] theorem of_fromRows (M₁ : Matrix m l A) (M₂ : Matrix o l A) :
    ofMatrix (Matrix.fromRows M₁ M₂) = fromRows (ofMatrix M₁) (ofMatrix M₂) := (rfl)
@[simp] theorem fromRows_inj {M₁ N₁ : CStarMatrix m l A} {M₂ N₂ : CStarMatrix o l A} :
    fromRows M₁ M₂ = fromRows N₁ N₂ ↔ M₁ = N₁ ∧ M₂ = N₂ := by
  simp only [← ofMatrix.symm.injective.eq_iff, ofMatrix_symm_fromRows, Matrix.fromRows_ext_iff]
@[simp] theorem fromRows_zero [Zero A] :
    fromRows (0 : CStarMatrix m l A) (0 : CStarMatrix o l A) = 0 := by ext (_ | _) _ <;> rfl
@[simp] theorem fromRows_eq_zero_iff [Zero A] {M₁ : CStarMatrix m l A} {M₂ : CStarMatrix o l A} :
    fromRows M₁ M₂ = 0 ↔ M₁ = 0 ∧ M₂ = 0 := by rw [← fromRows_zero, fromRows_inj]
@[simp] theorem fromRows_add [Add A] (M₁ N₁ : CStarMatrix m l A) (M₂ N₂ : CStarMatrix o l A) :
    fromRows M₁ M₂ + fromRows N₁ N₂ = fromRows (M₁ + N₁) (M₂ + N₂) := by ext (_ | _) _ <;> rfl
@[simp] theorem fromRows_sub [Sub A] (M₁ N₁ : CStarMatrix m l A) (M₂ N₂ : CStarMatrix o l A) :
    fromRows M₁ M₂ - fromRows N₁ N₂ = fromRows (M₁ - N₁) (M₂ - N₂) := by ext (_ | _) _ <;> rfl
@[simp] theorem fromRows_smul [SMul R A] (r : R) (M₁ : CStarMatrix m l A) (M₂ : CStarMatrix o l A) :
    r • fromRows M₁ M₂ = fromRows (r • M₁) (r • M₂) := by ext (_ | _) _ <;> rfl
section
variable (M₁ : CStarMatrix m l A) (M₂ : CStarMatrix m n A)
/-- Stack matrices of sizes `m × l` and `m × n` horizontally into a `m × (l ⊕ n)` `CStarMatrix`. -/
def fromCols : CStarMatrix m (l ⊕ n) A :=
  ofMatrix (Matrix.fromCols (ofMatrix.symm M₁) (ofMatrix.symm M₂))
@[simp] theorem ofMatrix_symm_fromCols :
    ofMatrix.symm (fromCols M₁ M₂) = Matrix.fromCols (ofMatrix.symm M₁) (ofMatrix.symm M₂) := (rfl)
@[simp] theorem fromCols_apply_inl (i : m) (j : l) : fromCols M₁ M₂ i (.inl j) = M₁ i j := (rfl)
@[simp] theorem fromCols_apply_inr (i : m) (j : n) : fromCols M₁ M₂ i (.inr j) = M₂ i j := (rfl)
@[simp] theorem fromCols_neg [Neg A] : -fromCols M₁ M₂ = fromCols (-M₁) (-M₂) :=
  ofMatrix.symm.injective <| by
    simp only [ofMatrix_symm_neg, ofMatrix_symm_fromCols, Matrix.fromCols_neg]
@[simp] theorem map_fromCols (f : A → B) : (fromCols M₁ M₂).map f =
    fromCols (M₁.map f) (M₂.map f) :=
  ofMatrix.symm.injective <| by
    simp only [ofMatrix_symm_map, ofMatrix_symm_fromCols, Matrix.fromCols_map]
/-- The conjugate transpose of a column stack is a row stack of conjugate transposes. -/
@[simp] theorem conjTranspose_fromCols [Star A] :
    (fromCols M₁ M₂).conjTranspose = fromRows M₁.conjTranspose M₂.conjTranspose :=
  ofMatrix.symm.injective <| by
    simp only [ofMatrix_symm_conjTranspose, ofMatrix_symm_fromCols, ofMatrix_symm_fromRows,
      Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose]
end
section
variable (M N : CStarMatrix m (l ⊕ n) A)
/-- Extract the left `m × l` column block of `M : CStarMatrix m (l ⊕ n) A`. -/
def toCols₁ : CStarMatrix m l A := ofMatrix (ofMatrix.symm M).toCols₁
/-- Extract the right `m × n` column block of `M : CStarMatrix m (l ⊕ n) A`. -/
def toCols₂ : CStarMatrix m n A := ofMatrix (ofMatrix.symm M).toCols₂
@[simp] theorem ofMatrix_symm_toCols₁ : ofMatrix.symm M.toCols₁ = (ofMatrix.symm M).toCols₁ := (rfl)
@[simp] theorem ofMatrix_symm_toCols₂ : ofMatrix.symm M.toCols₂ = (ofMatrix.symm M).toCols₂ := (rfl)
@[simp] theorem toCols₁_apply (i : m) (j : l) : M.toCols₁ i j = M i (.inl j) := (rfl)
@[simp] theorem toCols₂_apply (i : m) (j : n) : M.toCols₂ i j = M i (.inr j) := (rfl)
@[simp] theorem toCols₁_fromCols (M₁ : CStarMatrix m l A) (M₂ : CStarMatrix m n A) :
    (fromCols M₁ M₂).toCols₁ = M₁ := (rfl)
@[simp] theorem toCols₂_fromCols (M₁ : CStarMatrix m l A) (M₂ : CStarMatrix m n A) :
    (fromCols M₁ M₂).toCols₂ = M₂ := (rfl)
@[simp] theorem toCols₁_zero [Zero A] : (0 : CStarMatrix m (l ⊕ n) A).toCols₁ = 0 := (rfl)
@[simp] theorem toCols₂_zero [Zero A] : (0 : CStarMatrix m (l ⊕ n) A).toCols₂ = 0 := (rfl)
@[simp] theorem toCols₁_add [Add A] : (M + N).toCols₁ = M.toCols₁ + N.toCols₁ := (rfl)
@[simp] theorem toCols₂_add [Add A] : (M + N).toCols₂ = M.toCols₂ + N.toCols₂ := (rfl)
@[simp] theorem toCols₁_neg [Neg A] : (-M).toCols₁ = -M.toCols₁ := (rfl)
@[simp] theorem toCols₂_neg [Neg A] : (-M).toCols₂ = -M.toCols₂ := (rfl)
@[simp] theorem toCols₁_sub [Sub A] : (M - N).toCols₁ = M.toCols₁ - N.toCols₁ := (rfl)
@[simp] theorem toCols₂_sub [Sub A] : (M - N).toCols₂ = M.toCols₂ - N.toCols₂ := (rfl)
@[simp] theorem toCols₁_smul [SMul R A] (r : R) : (r • M).toCols₁ = r • M.toCols₁ := (rfl)
@[simp] theorem toCols₂_smul [SMul R A] (r : R) : (r • M).toCols₂ = r • M.toCols₂ := (rfl)
@[simp] theorem toCols₁_map (f : A → B) : (M.map f).toCols₁ = M.toCols₁.map f := (rfl)
@[simp] theorem toCols₂_map (f : A → B) : (M.map f).toCols₂ = M.toCols₂.map f := (rfl)
/-- Reassembling the left and right column blocks of `M` recovers `M`. -/
@[simp] theorem fromCols_toCols : fromCols M.toCols₁ M.toCols₂ = M :=
  ofMatrix.symm.injective <| by
    simp only [ofMatrix_symm_fromCols, ofMatrix_symm_toCols₁, ofMatrix_symm_toCols₂,
      Matrix.fromCols_toCols]
end
@[simp] theorem toRows₁_conjTranspose [Star A] (M : CStarMatrix m (l ⊕ n) A) :
    M.conjTranspose.toRows₁ = M.toCols₁.conjTranspose := (rfl)
@[simp] theorem toRows₂_conjTranspose [Star A] (M : CStarMatrix m (l ⊕ n) A) :
    M.conjTranspose.toRows₂ = M.toCols₂.conjTranspose := (rfl)
@[simp] theorem toCols₁_conjTranspose [Star A] (M : CStarMatrix (m ⊕ o) l A) :
    M.conjTranspose.toCols₁ = M.toRows₁.conjTranspose := (rfl)
@[simp] theorem toCols₂_conjTranspose [Star A] (M : CStarMatrix (m ⊕ o) l A) :
    M.conjTranspose.toCols₂ = M.toRows₂.conjTranspose := (rfl)
/-- The conjugate transpose of a row stack is a column stack of conjugate transposes. -/
@[simp] theorem conjTranspose_fromRows [Star A] (M₁ : CStarMatrix m l A)
    (M₂ : CStarMatrix o l A) :
    (fromRows M₁ M₂).conjTranspose = fromCols M₁.conjTranspose M₂.conjTranspose :=
  ofMatrix.symm.injective <| by
    simp only [ofMatrix_symm_conjTranspose, ofMatrix_symm_fromRows, ofMatrix_symm_fromCols,
      Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose]
@[simp] theorem of_fromCols (M₁ : Matrix m l A) (M₂ : Matrix m n A) :
    ofMatrix (Matrix.fromCols M₁ M₂) = fromCols (ofMatrix M₁) (ofMatrix M₂) := (rfl)
@[simp] theorem fromCols_inj {M₁ N₁ : CStarMatrix m l A} {M₂ N₂ : CStarMatrix m n A} :
    fromCols M₁ M₂ = fromCols N₁ N₂ ↔ M₁ = N₁ ∧ M₂ = N₂ := by
  simp only [← ofMatrix.symm.injective.eq_iff, ofMatrix_symm_fromCols, Matrix.fromCols_ext_iff]
@[simp] theorem fromCols_zero [Zero A] :
    fromCols (0 : CStarMatrix m l A) (0 : CStarMatrix m n A) = 0 := by ext _ (_ | _) <;> rfl
@[simp] theorem fromCols_eq_zero_iff [Zero A] {M₁ : CStarMatrix m l A} {M₂ : CStarMatrix m n A} :
    fromCols M₁ M₂ = 0 ↔ M₁ = 0 ∧ M₂ = 0 := by rw [← fromCols_zero, fromCols_inj]
@[simp] theorem fromCols_add [Add A] (M₁ N₁ : CStarMatrix m l A) (M₂ N₂ : CStarMatrix m n A) :
    fromCols M₁ M₂ + fromCols N₁ N₂ = fromCols (M₁ + N₁) (M₂ + N₂) := by ext _ (_ | _) <;> rfl
@[simp] theorem fromCols_sub [Sub A] (M₁ N₁ : CStarMatrix m l A) (M₂ N₂ : CStarMatrix m n A) :
    fromCols M₁ M₂ - fromCols N₁ N₂ = fromCols (M₁ - N₁) (M₂ - N₂) := by ext _ (_ | _) <;> rfl
@[simp] theorem fromCols_smul [SMul R A] (r : R) (M₁ : CStarMatrix m l A) (M₂ : CStarMatrix m n A) :
    r • fromCols M₁ M₂ = fromCols (r • M₁) (r • M₂) := by ext _ (_ | _) <;> rfl
@[simp] theorem fromRows_fromCols_eq_fromBlocks (M₁₁ : CStarMatrix m l A) (M₁₂ : CStarMatrix m n A)
    (M₂₁ : CStarMatrix o l A) (M₂₂ : CStarMatrix o n A) :
    fromRows (fromCols M₁₁ M₁₂) (fromCols M₂₁ M₂₂) = fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ :=
  ofMatrix.symm.injective <| by
    simp only [ofMatrix_symm_fromRows, ofMatrix_symm_fromCols, ofMatrix_symm_fromBlocks,
      Matrix.fromRows_fromCols_eq_fromBlocks]
@[simp] theorem fromCols_fromRows_eq_fromBlocks (M₁₁ : CStarMatrix m l A) (M₁₂ : CStarMatrix m n A)
    (M₂₁ : CStarMatrix o l A) (M₂₂ : CStarMatrix o n A) :
    fromCols (fromRows M₁₁ M₂₁) (fromRows M₁₂ M₂₂) = fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ :=
  ofMatrix.symm.injective <| by
    simp only [ofMatrix_symm_fromCols, ofMatrix_symm_fromRows, ofMatrix_symm_fromBlocks,
      Matrix.fromCols_fromRows_eq_fromBlocks]
/-- Left-multiplication of a column-partitioned `CStarMatrix` acts on each column block. -/
@[simp] theorem mul_fromCols [Fintype l] [AddCommMonoid A] [Mul A] (M : CStarMatrix m l A)
    (N₁ : CStarMatrix l k A) (N₂ : CStarMatrix l n A) :
    M * fromCols N₁ N₂ = fromCols (M * N₁) (M * N₂) := by ext _ (_ | _) <;> simp [mul_apply]
/-- Multiplying a vertical row stack by a horizontal column stack yields a four-block matrix. -/
theorem fromRows_mul_fromCols [Fintype l] [AddCommMonoid A] [Mul A] (M₁ : CStarMatrix m l A)
    (M₂ : CStarMatrix o l A) (N₁ : CStarMatrix l k A) (N₂ : CStarMatrix l n A) :
    fromRows M₁ M₂ * fromCols N₁ N₂ = fromBlocks (M₁ * N₁) (M₁ * N₂) (M₂ * N₁) (M₂ * N₂) := by
  simp
/-- Multiplying a horizontal column stack by a vertical row stack sums the block products. -/
@[simp] theorem fromCols_mul_fromRows [Fintype l] [Fintype n] [AddCommMonoid A] [Mul A]
    (M₁ : CStarMatrix m l A) (M₂ : CStarMatrix m n A) (N₁ : CStarMatrix l k A)
    (N₂ : CStarMatrix n k A) : fromCols M₁ M₂ * fromRows N₁ N₂ = M₁ * N₁ + M₂ * N₂ := by
  ext; simp [mul_apply, Fintype.sum_sum_type]
/-- Action of a column-partitioned `CStarMatrix` on a four-block `CStarMatrix`. -/
@[simp] theorem fromCols_mul_fromBlocks [Fintype l] [Fintype n] [AddCommMonoid A] [Mul A]
    (M₁ : CStarMatrix k l A) (M₂ : CStarMatrix k n A) (N₁₁ : CStarMatrix l m A)
    (N₁₂ : CStarMatrix l o A) (N₂₁ : CStarMatrix n m A) (N₂₂ : CStarMatrix n o A) :
    fromCols M₁ M₂ * fromBlocks N₁₁ N₁₂ N₂₁ N₂₂ =
      fromCols (M₁ * N₁₁ + M₂ * N₂₁) (M₁ * N₁₂ + M₂ * N₂₂) := by
  ext _ (_ | _) <;> simp [mul_apply, Fintype.sum_sum_type]
/-- Inner product of two vertical row stacks as a sum of `l × n` products. -/
theorem conjTranspose_fromRows_mul_fromRows [Fintype m] [Fintype o]
    [AddCommMonoid A] [Mul A] [Star A] (M₁ : CStarMatrix m l A) (M₂ : CStarMatrix o l A)
    (N₁ : CStarMatrix m n A) (N₂ : CStarMatrix o n A) :
    (fromRows M₁ M₂).conjTranspose * fromRows N₁ N₂ =
      M₁.conjTranspose * N₁ + M₂.conjTranspose * N₂ := by
  rw [conjTranspose_fromRows, fromCols_mul_fromRows]
/-- Outer product of two vertical row stacks as a four-block `CStarMatrix`. -/
theorem fromRows_mul_conjTranspose_fromRows [Fintype l] [AddCommMonoid A] [Mul A] [Star A]
    (M₁ : CStarMatrix m l A) (M₂ : CStarMatrix o l A) (N₁ : CStarMatrix k l A)
    (N₂ : CStarMatrix p l A) :
    fromRows M₁ M₂ * (fromRows N₁ N₂).conjTranspose = fromBlocks (M₁ * N₁.conjTranspose)
      (M₁ * N₂.conjTranspose) (M₂ * N₁.conjTranspose) (M₂ * N₂.conjTranspose) := by
  rw [conjTranspose_fromRows, fromRows_mul_fromCols]
/-- Action of a four-block `CStarMatrix` on a vertical row stack. -/
@[simp] theorem fromBlocks_mul_fromRows [Fintype l] [Fintype n] [AddCommMonoid A] [Mul A]
    (M₁₁ : CStarMatrix m l A) (M₁₂ : CStarMatrix m n A) (M₂₁ : CStarMatrix o l A)
    (M₂₂ : CStarMatrix o n A) (N₁ : CStarMatrix l k A) (N₂ : CStarMatrix n k A) :
    fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ * fromRows N₁ N₂ =
      fromRows (M₁₁ * N₁ + M₁₂ * N₂) (M₂₁ * N₁ + M₂₂ * N₂) := by
  ext (_ | _) _ <;> simp [mul_apply, Fintype.sum_sum_type]
section
variable [Zero A]
section
variable (M : CStarMatrix m l A) (N : CStarMatrix o n A)
/-- The block-diagonal direct sum `M ⊕ N` of two rectangular `CStarMatrix` values. -/
def blockSum : CStarMatrix (m ⊕ o) (l ⊕ n) A := fromBlocks M 0 0 N
theorem blockSum_def : blockSum M N = fromBlocks M 0 0 N := (rfl)
@[simp] theorem ofMatrix_symm_blockSum : ofMatrix.symm (blockSum M N) =
    Matrix.fromBlocks (ofMatrix.symm M) 0 0 (ofMatrix.symm N) := (rfl)
@[simp] theorem toBlocks₁₁_blockSum : (blockSum M N).toBlocks₁₁ = M := (rfl)
@[simp] theorem toBlocks₁₂_blockSum : (blockSum M N).toBlocks₁₂ = 0 := (rfl)
@[simp] theorem toBlocks₂₁_blockSum : (blockSum M N).toBlocks₂₁ = 0 := (rfl)
@[simp] theorem toBlocks₂₂_blockSum : (blockSum M N).toBlocks₂₂ = N := (rfl)
@[simp] theorem blockSum_apply_inl_inl (i : m) (j : l) : blockSum M N (.inl i) (.inl j) = M i j :=
  (rfl)
@[simp] theorem blockSum_apply_inl_inr (i : m) (j : n) : blockSum M N (.inl i) (.inr j) = 0 := (rfl)
@[simp] theorem blockSum_apply_inr_inl (i : o) (j : l) : blockSum M N (.inr i) (.inl j) = 0 := (rfl)
@[simp] theorem blockSum_apply_inr_inr (i : o) (j : n) : blockSum M N (.inr i) (.inr j) = N i j :=
  (rfl)
@[simp] theorem map_blockSum [Zero B] {f : A → B} (hf : f 0 = 0) :
    (blockSum M N).map f = blockSum (M.map f) (N.map f) := by simp [blockSum_def, map_zero hf]
end
@[simp] theorem blockSum_smul [SMulZeroClass R A] (r : R) (M : CStarMatrix m l A)
    (N : CStarMatrix o n A) : r • blockSum M N = blockSum (r • M) (r • N) := by
  ext (_ | _) (_ | _) <;> simp
@[simp] theorem blockSum_inj {M₁ M₂ : CStarMatrix m l A} {N₁ N₂ : CStarMatrix o n A} :
    blockSum M₁ N₁ = blockSum M₂ N₂ ↔ M₁ = M₂ ∧ N₁ = N₂ := by simp [blockSum_def]
@[simp] theorem blockSum_zero :
    blockSum (0 : CStarMatrix m l A) (0 : CStarMatrix o n A) = 0 := fromBlocks_zero
@[simp] theorem blockSum_eq_zero_iff {M : CStarMatrix m l A} {N : CStarMatrix o n A} :
    blockSum M N = 0 ↔ M = 0 ∧ N = 0 := by rw [← blockSum_zero, blockSum_inj]
@[simp] theorem blockSum_one [DecidableEq l] [DecidableEq m] [One A] :
    blockSum (1 : CStarMatrix l l A) (1 : CStarMatrix m m A) = 1 := fromBlocks_one
end
@[simp] theorem blockSum_neg [NegZeroClass A] (M : CStarMatrix m l A) (N : CStarMatrix o n A) :
    -blockSum M N = blockSum (-M) (-N) := by ext (_ | _) (_ | _) <;> simp
@[simp] theorem blockSum_conjTranspose [AddMonoid A] [StarAddMonoid A] (M : CStarMatrix m l A)
    (N : CStarMatrix o n A) : (blockSum M N).conjTranspose =
      blockSum M.conjTranspose N.conjTranspose := by simp [blockSum_def]
@[simp] theorem blockSum_add [AddZeroClass A] (M₁ M₂ : CStarMatrix m l A)
    (N₁ N₂ : CStarMatrix o n A) : blockSum M₁ N₁ + blockSum M₂ N₂ = blockSum (M₁ + M₂) (N₁ + N₂) :=
  by simp [blockSum_def]
@[simp] theorem blockSum_sub [SubNegZeroMonoid A] (M₁ M₂ : CStarMatrix m l A)
    (N₁ N₂ : CStarMatrix o n A) : blockSum M₁ N₁ - blockSum M₂ N₂ = blockSum (M₁ - M₂) (N₁ - N₂) :=
  by ext (_ | _) (_ | _) <;> simp
@[simp] theorem blockSum_mul [Fintype l] [Fintype n] [NonUnitalNonAssocSemiring A]
    (M₁ : CStarMatrix m l A) (N₁ : CStarMatrix o n A) (M₂ : CStarMatrix l k A)
    (N₂ : CStarMatrix n p A) : blockSum M₁ N₁ * blockSum M₂ N₂ = blockSum (M₁ * M₂) (N₁ * N₂) := by
  simp [blockSum_def, fromBlocks_mul]
/-- Action of a block-diagonal `CStarMatrix` on a vertical row stack. -/
@[simp] theorem blockSum_mul_fromRows [Fintype l] [Fintype n] [NonUnitalNonAssocSemiring A]
    (M₁ : CStarMatrix m l A) (M₂ : CStarMatrix o n A) (N₁ : CStarMatrix l k A)
    (N₂ : CStarMatrix n k A) : blockSum M₁ M₂ * fromRows N₁ N₂ = fromRows (M₁ * N₁) (M₂ * N₂) := by
  simp [blockSum_def]
/-- Action of a horizontal column stack on a block-diagonal `CStarMatrix`. -/
@[simp] theorem fromCols_mul_blockSum [Fintype l] [Fintype n] [NonUnitalNonAssocSemiring A]
    (M₁ : CStarMatrix m l A) (M₂ : CStarMatrix m n A) (N₁ : CStarMatrix l k A)
    (N₂ : CStarMatrix n o A) : fromCols M₁ M₂ * blockSum N₁ N₂ = fromCols (M₁ * N₁) (M₂ * N₂) := by
  simp [blockSum_def]
@[simp] theorem star_blockSum [AddMonoid A] [StarAddMonoid A] (M : CStarMatrix m m A)
    (N : CStarMatrix n n A) : star (blockSum M N) = blockSum (star M) (star N) :=
  blockSum_conjTranspose M N
section
variable {P : CStarMatrix m m A} {Q : CStarMatrix n n A}
/-- A block-diagonal square matrix is idempotent iff both blocks are idempotent. -/
@[simp] theorem isIdempotentElem_blockSum_iff [Fintype m] [Fintype n]
    [NonUnitalNonAssocSemiring A] :
    IsIdempotentElem (blockSum P Q) ↔ IsIdempotentElem P ∧ IsIdempotentElem Q := by
  simp [IsIdempotentElem]
/-- A block-diagonal square matrix is self-adjoint iff both blocks are self-adjoint. -/
@[simp] theorem isSelfAdjoint_blockSum_iff [AddMonoid A] [StarAddMonoid A] :
    IsSelfAdjoint (blockSum P Q) ↔ IsSelfAdjoint P ∧ IsSelfAdjoint Q := by simp [IsSelfAdjoint]
/-- A block-diagonal square matrix is a star projection iff both blocks are star projections. -/
@[simp] theorem isStarProjection_blockSum_iff [Fintype m] [Fintype n]
    [NonUnitalNonAssocSemiring A] [StarAddMonoid A] :
    IsStarProjection (blockSum P Q) ↔ IsStarProjection P ∧ IsStarProjection Q := by
  simp [isStarProjection_iff, and_and_and_comm]
end
/-- For a star projection `p`, `fromRows p 0 * (fromRows p 0)ᴴ = blockSum p 0`. -/
theorem _root_.IsStarProjection.fromRows_zero_mul_conjTranspose_fromRows_zero [Fintype m]
    [NonUnitalNonAssocSemiring A] [StarAddMonoid A] {p : CStarMatrix m m A}
    (hp : IsStarProjection p) :
    fromRows p (0 : CStarMatrix n m A) * (fromRows p (0 : CStarMatrix n m A)).conjTranspose =
      blockSum p (0 : CStarMatrix n n A) := by
  rw [fromRows_mul_conjTranspose_fromRows]
  simp [hp.isSelfAdjoint.conjTranspose_eq, hp.isIdempotentElem.eq, blockSum_def]
/-- For orthogonal projections `p₁, p₂`, `fromRows p₁ p₂ * (fromRows p₁ p₂)ᴴ = blockSum p₁ p₂`. -/
theorem _root_.IsStarProjection.fromRows_mul_conjTranspose_fromRows_eq_blockSum [Fintype n]
    [NonUnitalNonAssocSemiring A] [StarRing A] {p₁ p₂ : CStarMatrix n n A}
    (hp₁ : IsStarProjection p₁) (hp₂ : IsStarProjection p₂) (h₁₂ : p₁ * p₂ = 0) :
    fromRows p₁ p₂ * (fromRows p₁ p₂).conjTranspose = blockSum p₁ p₂ := by
  have h₂₁ : p₂ * p₁ = 0 := by
    simpa [hp₁.isSelfAdjoint.conjTranspose_eq, hp₂.isSelfAdjoint.conjTranspose_eq] using
      congrArg CStarMatrix.conjTranspose h₁₂
  rw [fromRows_mul_conjTranspose_fromRows, hp₁.isSelfAdjoint.conjTranspose_eq,
    hp₂.isSelfAdjoint.conjTranspose_eq, hp₁.isIdempotentElem.eq,
    hp₂.isIdempotentElem.eq, h₁₂, h₂₁, ← blockSum_def]
section
variable [Semiring R] [AddCommMonoid A] [Module R A]
@[simp] theorem reindexₗ_sumAssoc_blockSum (M₁ : CStarMatrix m₁ n₁ A) (M₂ : CStarMatrix m₂ n₂ A)
    (M₃ : CStarMatrix m₃ n₃ A) : reindexₗ R A (.sumAssoc m₁ m₂ m₃) (.sumAssoc n₁ n₂ n₃)
      (blockSum (blockSum M₁ M₂) M₃) = blockSum M₁ (blockSum M₂ M₃) := by
  apply ofMatrix.symm.injective
  rw [ofMatrix_symm_reindexₗ, Matrix.reindex_apply]
  ext (_ | _ | _) (_ | _ | _) <;> simp [Matrix.submatrix_apply, blockSum_def]
@[simp] theorem reindexₗ_sumComm_blockSum (M₁ : CStarMatrix m₁ n₁ A) (M₂ : CStarMatrix m₂ n₂ A) :
    reindexₗ R A (Equiv.sumComm m₁ m₂) (Equiv.sumComm n₁ n₂) (blockSum M₁ M₂) =
      blockSum M₂ M₁ := by
  apply ofMatrix.symm.injective
  rw [ofMatrix_symm_reindexₗ, Matrix.reindex_apply]
  ext (_ | _) (_ | _) <;> simp [Matrix.submatrix_apply, blockSum_def]
@[simp] theorem reindexₐ_sumAssoc_blockSum [Fintype l] [Fintype m] [Fintype n] [Mul A] [Star A]
    (M₁ : CStarMatrix l l A) (M₂ : CStarMatrix m m A) (M₃ : CStarMatrix n n A) :
    reindexₐ R A (Equiv.sumAssoc l m n) (blockSum (blockSum M₁ M₂) M₃) =
      blockSum M₁ (blockSum M₂ M₃) :=
  (reindexₗ_self_eq_reindexₐ ..).symm.trans (reindexₗ_sumAssoc_blockSum M₁ M₂ M₃)
@[simp] theorem reindexₐ_sumComm_blockSum [Fintype m] [Fintype n] [Mul A] [Star A]
    (M : CStarMatrix m m A) (N : CStarMatrix n n A) :
    reindexₐ R A (.sumComm m n) (blockSum M N) = blockSum N M :=
  (reindexₗ_self_eq_reindexₐ ..).symm.trans (reindexₗ_sumComm_blockSum M N)
end
/-- Conjugating `blockSum (blockSum M₁ M₂) M₃` by `(permMatrix A (Equiv.sumAssoc l m n))ᴴ` on
the left and `permMatrix A (Equiv.sumAssoc l m n)` on the right reassociates the blocks to
`blockSum M₁ (blockSum M₂ M₃)`. -/
theorem conjTranspose_permMatrix_mul_blockSum_mul_permMatrix_sumAssoc [Fintype l] [Fintype m]
    [Fintype n] [DecidableEq l] [DecidableEq m] [DecidableEq n] [NonAssocSemiring A] [StarRing A]
    (M₁ : CStarMatrix l l A) (M₂ : CStarMatrix m m A) (M₃ : CStarMatrix n n A) :
    (permMatrix A (Equiv.sumAssoc l m n)).conjTranspose * blockSum (blockSum M₁ M₂) M₃ *
      permMatrix A (Equiv.sumAssoc l m n) = blockSum M₁ (blockSum M₂ M₃) := by
  rw [conjTranspose_permMatrix_mul_mul_permMatrix_eq_reindexₐ (R := ℕ), reindexₐ_sumAssoc_blockSum]
/-- Conjugating `blockSum M N` by `(permMatrix A (.sumComm m n))ᴴ` on the left and
`permMatrix A (.sumComm m n)` on the right swaps the blocks to `blockSum N M`. -/
theorem conjTranspose_permMatrix_mul_blockSum_mul_permMatrix_sumComm [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [NonAssocSemiring A] [StarRing A]
    (M : CStarMatrix m m A) (N : CStarMatrix n n A) :
    (permMatrix A (Equiv.sumComm m n)).conjTranspose * blockSum M N *
      permMatrix A (Equiv.sumComm m n) = blockSum N M := by
  rw [conjTranspose_permMatrix_mul_mul_permMatrix_eq_reindexₐ (R := ℕ), reindexₐ_sumComm_blockSum]
/-- Decompose a four-block `CStarMatrix` into a diagonal `blockSum` plus a column-swapped
off-diagonal `blockSum`. -/
theorem fromBlocks_eq_blockSum_add_reindexₗ (R : Type*) [Semiring R] [AddCommMonoid A] [Module R A]
    (M₁₁ : CStarMatrix m l A) (M₁₂ : CStarMatrix m n A)
    (M₂₁ : CStarMatrix o l A) (M₂₂ : CStarMatrix o n A) :
    fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ = blockSum M₁₁ M₂₂ +
      reindexₗ R A (.refl _) (.sumComm n l) (blockSum M₁₂ M₂₁) := by
  ext (_ | _) (_ | _) <;> simp [Matrix.reindex, Matrix.submatrix]
section
variable [Fintype m] [Fintype n] [NonUnitalNonAssocSemiring A] [StarAddMonoid A]
/-- `blockSum` bundled as a non-unital `⋆`-algebra homomorphism on square matrix algebras. -/
def blockSumNonUnitalStarAlgHom (R : Type*) [Semiring R] [Module R A] :
    CStarMatrix m m A × CStarMatrix n n A →⋆ₙₐ[R] CStarMatrix (m ⊕ n) (m ⊕ n) A :=
  { toFun := fun P => blockSum P.1 P.2, map_smul' := fun r P => (blockSum_smul r P.1 P.2).symm,
    map_zero' := blockSum_zero, map_add' := fun P Q => (blockSum_add P.1 Q.1 P.2 Q.2).symm,
    map_mul' := fun P Q => (blockSum_mul P.1 P.2 Q.1 Q.2).symm,
    map_star' := fun P => (star_blockSum P.1 P.2).symm }
variable [Semiring R] [Module R A]
@[simp low] theorem blockSumNonUnitalStarAlgHom_apply (P : CStarMatrix m m A × CStarMatrix n n A) :
    blockSumNonUnitalStarAlgHom R P = blockSum P.1 P.2 := (rfl)
/-- The block-diagonal direct sum homomorphism `blockSumNonUnitalStarAlgHom` is injective. -/
theorem blockSumNonUnitalStarAlgHom_injective : Function.Injective (blockSumNonUnitalStarAlgHom R
    (m := m) (n := n) (A := A)) := fun _ _ h => Prod.ext (blockSum_inj.mp h).1 (blockSum_inj.mp h).2
/-- Upper-left corner inclusion `M ↦ blockSum M 0` as a non-unital `⋆`-algebra homomorphism. -/
def inlNonUnitalStarAlgHom (R n : Type*) [Semiring R] [Fintype n] [Module R A] :
    CStarMatrix m m A →⋆ₙₐ[R] CStarMatrix (m ⊕ n) (m ⊕ n) A :=
  (blockSumNonUnitalStarAlgHom R).comp (.inl R _ _)
@[simp low] theorem inlNonUnitalStarAlgHom_apply (M : CStarMatrix m m A) :
    inlNonUnitalStarAlgHom R n M = blockSum M 0 := (rfl)
/-- The upper-left corner inclusion `inlNonUnitalStarAlgHom` is injective. -/
theorem inlNonUnitalStarAlgHom_injective : Function.Injective
    (inlNonUnitalStarAlgHom R n (m := m) (A := A)) := fun _ _ h => (blockSum_inj.mp h).1
/-- Lower-right corner inclusion `N ↦ blockSum 0 N` as a non-unital `⋆`-algebra homomorphism. -/
def inrNonUnitalStarAlgHom (R m : Type*) [Semiring R] [Fintype m] [Module R A] :
    CStarMatrix n n A →⋆ₙₐ[R] CStarMatrix (m ⊕ n) (m ⊕ n) A :=
  (blockSumNonUnitalStarAlgHom R).comp (.inr R _ _)
@[simp low] theorem inrNonUnitalStarAlgHom_apply (N : CStarMatrix n n A) :
    inrNonUnitalStarAlgHom R m N = blockSum 0 N := (rfl)
/-- The lower-right corner inclusion `inrNonUnitalStarAlgHom` is injective. -/
theorem inrNonUnitalStarAlgHom_injective : Function.Injective
    (inrNonUnitalStarAlgHom R m (n := n) (A := A)) := fun _ _ h => (blockSum_inj.mp h).2
end
end Blocks

section Amplify
variable {k k₁ k₂ l m m₁ m₂ n n₁ n₂ R A B : Type*}
/-- Block-diagonal amplification `1_k ⊗ M` of `M : CStarMatrix m n A` along index type `k`. -/
def amplify (k : Type*) [DecidableEq k] [Zero A] (M : CStarMatrix m n A) :
    CStarMatrix (k × m) (k × n) A := ofMatrix (Matrix.reindex (.prodComm m k) (.prodComm n k)
  (Matrix.blockDiagonal fun _ : k => ofMatrix.symm M))
variable [DecidableEq k]
section
variable (M : CStarMatrix m n A)
@[simp] theorem ofMatrix_symm_amplify [Zero A] : ofMatrix.symm (amplify k M) =
    Matrix.reindex (.prodComm m k) (.prodComm n k)
      (Matrix.blockDiagonal fun _ : k => ofMatrix.symm M) := (rfl)
@[simp] theorem amplify_apply [Zero A] (i : k × m) (j : k × n) :
    amplify k M i j = if i.1 = j.1 then M i.2 j.2 else 0 := (rfl)
@[simp] theorem amplify_of_isEmpty [IsEmpty k] [Zero A] : amplify k M = 0 := Subsingleton.elim _ _
@[simp] theorem amplify_neg [NegZeroClass A] : -amplify k M = amplify k (-M) := by
  ext i j; by_cases h : i.1 = j.1 <;> simp [h]
@[simp] theorem amplify_conjTranspose [AddMonoid A] [StarAddMonoid A] :
    (amplify k M).conjTranspose = amplify k M.conjTranspose :=
  ofMatrix.symm.injective <| by
    simp only [ofMatrix_symm_conjTranspose, ofMatrix_symm_amplify,
      Matrix.conjTranspose_reindex, Matrix.blockDiagonal_conjTranspose]
@[simp] theorem map_amplify [Zero A] [Zero B] {f : A → B} (hf : f 0 = 0) :
    (amplify k M).map f = amplify k (M.map f) :=
  ofMatrix.symm.injective <| by
    simp only [ofMatrix_symm_map, ofMatrix_symm_amplify, Matrix.reindex_apply,
      ← Matrix.submatrix_map, Matrix.blockDiagonal_map _ f hf]
end
@[simp] theorem amplify_zero [Zero A] : amplify k (0 : CStarMatrix m n A) = 0 := by
  ext i j; simp [amplify_apply]
@[simp] theorem amplify_one [DecidableEq n] [Zero A] [One A] :
    amplify k (1 : CStarMatrix n n A) = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [amplify_apply, one_apply, Prod.ext_iff, ite_and]
@[simp] theorem amplify_add [AddZeroClass A] (M N : CStarMatrix m n A) :
    amplify k M + amplify k N = amplify k (M + N) :=
  ofMatrix.symm.injective <| by
    rw [ofMatrix_symm_add, ofMatrix_symm_amplify, ofMatrix_symm_amplify, ofMatrix_symm_amplify,
      ofMatrix_symm_add]
    exact congrArg (Matrix.reindex (.prodComm m k) (.prodComm n k))
      (Matrix.blockDiagonal_add (fun _ : k => ofMatrix.symm M)
        (fun _ : k => ofMatrix.symm N)).symm
@[simp] theorem amplify_sub [SubNegZeroMonoid A] (M N : CStarMatrix m n A) :
    amplify k M - amplify k N = amplify k (M - N) := by ext i j; by_cases h : i.1 = j.1 <;> simp [h]
@[simp] theorem amplify_smul [Zero A] [SMulZeroClass R A] (r : R) (M : CStarMatrix m n A) :
    r • amplify k M = amplify k (r • M) :=
  ofMatrix.symm.injective <| by
    rw [ofMatrix_symm_smul, ofMatrix_symm_amplify, ofMatrix_symm_amplify, ofMatrix_symm_smul]
    exact congrArg (Matrix.reindex (.prodComm m k) (.prodComm n k))
      (Matrix.blockDiagonal_smul r (fun _ : k => ofMatrix.symm M)).symm
@[simp] theorem amplify_mul [Fintype k] [Fintype m] [NonUnitalNonAssocSemiring A]
    (M : CStarMatrix l m A) (N : CStarMatrix m n A) :
    amplify k M * amplify k N = amplify k (M * N) :=
  ofMatrix.symm.injective <| by
    have hmul := congrArg ofMatrix.symm (reindexₗ_mul (R := ℕ) (.prodComm l k) (.prodComm m k)
      (.prodComm n k) (ofMatrix (Matrix.blockDiagonal fun _ : k => ofMatrix.symm M))
      (ofMatrix (Matrix.blockDiagonal fun _ : k => ofMatrix.symm N)))
    simp only [ofMatrix_symm_mul, ofMatrix_symm_reindexₗ, Equiv.symm_apply_apply] at hmul
    simp only [ofMatrix_symm_mul, ofMatrix_symm_amplify, hmul, ← Matrix.blockDiagonal_mul]
@[simp] theorem star_amplify [AddMonoid A] [StarAddMonoid A] (M : CStarMatrix n n A) :
    star (amplify k M) = amplify k (star M) := amplify_conjTranspose M
/-- Finite block-diagonal amplification over a nonempty index type `k` is injective. -/
theorem amplify_injective [Nonempty k] [Zero A] :
    Function.Injective (amplify k : CStarMatrix m n A → CStarMatrix (k × m) (k × n) A) :=
  fun _ _ h => let ⟨x⟩ := ‹Nonempty k›; ext fun i j => by
    simpa using congr_fun (congr_fun h (x, i)) (x, j)
@[simp] theorem amplify_inj [Nonempty k] [Zero A] {M N : CStarMatrix m n A} :
    amplify k M = amplify k N ↔ M = N := (amplify_injective (k := k)).eq_iff
@[simp] theorem amplify_eq_zero_iff [Nonempty k] [Zero A] {M : CStarMatrix m n A} :
    amplify k M = 0 ↔ M = 0 := by rw [← amplify_zero, amplify_inj]
section
variable {P : CStarMatrix n n A}
@[simp] theorem isIdempotentElem_amplify_iff [Fintype k] [Nonempty k] [Fintype n]
    [NonUnitalNonAssocSemiring A] :
    IsIdempotentElem (amplify k P) ↔ IsIdempotentElem P := by simp [IsIdempotentElem]
@[simp] theorem isSelfAdjoint_amplify_iff [Nonempty k] [AddMonoid A] [StarAddMonoid A] :
    IsSelfAdjoint (amplify k P) ↔ IsSelfAdjoint P := by simp [IsSelfAdjoint]
/-- Finite block-diagonal amplification preserves star projections. -/
theorem _root_.IsStarProjection.amplify (k : Type*) [Fintype k] [DecidableEq k] [Fintype n]
    [NonUnitalNonAssocSemiring A] [StarAddMonoid A] (hP : IsStarProjection P) :
    IsStarProjection (CStarMatrix.amplify k P) :=
  ⟨by rw [IsIdempotentElem, amplify_mul, hP.isIdempotentElem.eq],
    by rw [IsSelfAdjoint, star_amplify, hP.isSelfAdjoint.star_eq]⟩
@[simp] theorem isStarProjection_amplify_iff [Fintype k] [Nonempty k] [Fintype n]
    [NonUnitalNonAssocSemiring A] [StarAddMonoid A] :
    IsStarProjection (amplify k P) ↔ IsStarProjection P := by simp [isStarProjection_iff]
end
section
variable [Semiring R] [AddCommMonoid A] [Module R A]
@[simp] theorem reindexₗ_uniqueProd_amplify [Unique k] (M : CStarMatrix m n A) :
    reindexₗ R A (Equiv.uniqueProd m k) (Equiv.uniqueProd n k) (amplify k M) = M := by
  ext i j; simp [Matrix.reindex, Matrix.submatrix]
@[simp] theorem reindexₐ_uniqueProd_amplify [Fintype k] [Unique k] [Fintype m] [Mul A] [Star A]
    (M : CStarMatrix m m A) : reindexₐ R A (Equiv.uniqueProd m k) (amplify k M) = M :=
  (reindexₗ_self_eq_reindexₐ ..).symm.trans (reindexₗ_uniqueProd_amplify M)
section
variable [DecidableEq k₁] [DecidableEq k₂]
@[simp] theorem reindexₗ_prodCongr_amplify (eₖ : k₁ ≃ k₂) (eₘ : m₁ ≃ m₂) (eₙ : n₁ ≃ n₂)
    (M : CStarMatrix m₁ n₁ A) : reindexₗ R A (Equiv.prodCongr eₖ eₘ) (Equiv.prodCongr eₖ eₙ)
      (amplify k₁ M) = amplify k₂ (reindexₗ R A eₘ eₙ M) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Matrix.reindex, Matrix.submatrix]
@[simp] theorem reindexₗ_prodAssoc_amplify (M : CStarMatrix m n A) :
    reindexₗ R A (Equiv.prodAssoc k₁ k₂ m) (Equiv.prodAssoc k₁ k₂ n) (amplify (k₁ × k₂) M) =
      amplify k₁ (amplify k₂ M) := by
  ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩; simp [Matrix.reindex, Matrix.submatrix, Prod.ext_iff, ite_and]
@[simp] theorem reindexₗ_sumProdDistrib_amplify (M : CStarMatrix m n A) :
    reindexₗ R A (Equiv.sumProdDistrib k₁ k₂ m) (Equiv.sumProdDistrib k₁ k₂ n)
      (amplify (k₁ ⊕ k₂) M) = blockSum (amplify k₁ M) (amplify k₂ M) := by
  ext (⟨i₁, i₂⟩ | ⟨i₁, i₂⟩) (⟨j₁, j₂⟩ | ⟨j₁, j₂⟩) <;> simp [Matrix.reindex, Matrix.submatrix]
section
variable [Fintype k₁] [Fintype k₂] [Fintype m] [Mul A] [Star A]
@[simp] theorem reindexₐ_prodCongr_amplify [Fintype n] (eₖ : k₁ ≃ k₂) (e : m ≃ n)
    (M : CStarMatrix m m A) : reindexₐ R A (.prodCongr eₖ e) (amplify k₁ M) =
      amplify k₂ (reindexₐ R A e M) := by
  rw [← reindexₗ_self_eq_reindexₐ, ← reindexₗ_self_eq_reindexₐ]; exact reindexₗ_prodCongr_amplify ..
@[simp] theorem reindexₐ_prodAssoc_amplify (M : CStarMatrix m m A) :
    reindexₐ R A (Equiv.prodAssoc k₁ k₂ m) (amplify (k₁ × k₂) M) = amplify k₁ (amplify k₂ M) :=
  (reindexₗ_self_eq_reindexₐ ..).symm.trans (reindexₗ_prodAssoc_amplify M)
@[simp] theorem reindexₐ_sumProdDistrib_amplify (M : CStarMatrix m m A) :
    reindexₐ R A (Equiv.sumProdDistrib k₁ k₂ m) (amplify (k₁ ⊕ k₂) M) =
      blockSum (amplify k₁ M) (amplify k₂ M) :=
  (reindexₗ_self_eq_reindexₐ ..).symm.trans (reindexₗ_sumProdDistrib_amplify M)
end
end
end
section
variable [Fintype n] [NonUnitalNonAssocSemiring A] [StarAddMonoid A]
/-- Finite block-diagonal amplification bundled as a non-unital `⋆`-algebra homomorphism. -/
def amplifyNonUnitalStarAlgHom (R k : Type*) [Fintype k] [DecidableEq k] [Semiring R] [Module R A] :
    CStarMatrix n n A →⋆ₙₐ[R] CStarMatrix (k × n) (k × n) A :=
  (compStarAlgEquiv R k n A).toNonUnitalStarAlgHom.comp
    (diagonalNonUnitalStarAlgHom R k (CStarMatrix n n A))
variable [Fintype k] [Semiring R] [Module R A]
@[simp low] theorem amplifyNonUnitalStarAlgHom_apply (M : CStarMatrix n n A) :
    amplifyNonUnitalStarAlgHom R k M = amplify k M := by
  ext i j
  by_cases h : i.1 = j.1 <;> simp [amplifyNonUnitalStarAlgHom, h]
/-- `amplifyNonUnitalStarAlgHom` over a nonempty index type `k` is injective. -/
theorem amplifyNonUnitalStarAlgHom_injective [Nonempty k] :
    Function.Injective (amplifyNonUnitalStarAlgHom R k (n := n) (A := A)) := fun _ _ h =>
  amplify_injective (by simpa only [amplifyNonUnitalStarAlgHom_apply] using h)
end
section
variable [Fintype n] [DecidableEq n] [Semiring A] [StarAddMonoid A]
/-- Unital finite block-diagonal amplification bundled as a `⋆`-algebra homomorphism. -/
def amplifyStarAlgHom (R k : Type*) [Fintype k] [DecidableEq k] [CommSemiring R] [Algebra R A] :
    CStarMatrix n n A →⋆ₐ[R] CStarMatrix (k × n) (k × n) A := { amplifyNonUnitalStarAlgHom R k with
  map_one' := by
    change amplifyNonUnitalStarAlgHom R k 1 = 1
    rw [amplifyNonUnitalStarAlgHom_apply, amplify_one]
  commutes' r := by
    change amplifyNonUnitalStarAlgHom R k (algebraMap R (CStarMatrix n n A) r) =
      algebraMap R (CStarMatrix (k × n) (k × n) A) r
    rw [amplifyNonUnitalStarAlgHom_apply]
    ext ⟨_, _⟩ ⟨_, _⟩; simp [algebraMap_apply, Prod.ext_iff, ite_and] }
variable [Fintype k] [CommSemiring R] [Algebra R A]
@[simp low] theorem amplifyStarAlgHom_apply (M : CStarMatrix n n A) :
    amplifyStarAlgHom R k M = amplify k M := by
  ext i j
  by_cases h : i.1 = j.1 <;> simp [amplifyStarAlgHom, amplifyNonUnitalStarAlgHom, h]
/-- `amplifyStarAlgHom` over a nonempty index type `k` is injective. -/
theorem amplifyStarAlgHom_injective [Nonempty k] :
    Function.Injective (amplifyStarAlgHom R k (n := n) (A := A)) := fun _ _ h =>
  amplify_injective (by simpa only [amplifyStarAlgHom_apply] using h)
end
@[simp] theorem amplify_pow [Fintype k] [Fintype n] [DecidableEq n] [Semiring A]
    (M : CStarMatrix n n A) (r : ℕ) : amplify k M ^ r = amplify k (M ^ r) := by
  let f : CStarMatrix n n A →+* CStarMatrix (k × n) (k × n) A :=
    { toFun := amplify k
      map_one' := amplify_one
      map_mul' := fun _ _ => (amplify_mul _ _).symm
      map_zero' := amplify_zero
      map_add' := fun _ _ => (amplify_add _ _).symm }
  exact (map_pow f M r).symm
end Amplify

section Norms
variable {k l m n o A : Type*} [Fintype m] [Fintype n] [NonUnitalCStarAlgebra A]
  [PartialOrder A] [StarOrderedRing A]
section
variable [Fintype l] [Fintype o]
/-- The operator norm of a block-diagonal `CStarMatrix` is the maximum of its block norms. -/
@[simp] theorem norm_blockSum (M : CStarMatrix m l A) (N : CStarMatrix o n A) :
    ‖blockSum M N‖ = max ‖M‖ ‖N‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (le_max_of_le_left (norm_nonneg M))).mp <| by
    have hsq := NonUnitalStarAlgHom.norm_map
      (blockSumNonUnitalStarAlgHom ℂ (m := l) (n := n) (A := A))
      blockSumNonUnitalStarAlgHom_injective (M.conjTranspose * M, N.conjTranspose * N)
    rw [blockSumNonUnitalStarAlgHom_apply, Prod.norm_def] at hsq
    rw [← norm_conjTranspose_mul_self, blockSum_conjTranspose, blockSum_mul, hsq,
      norm_conjTranspose_mul_self, norm_conjTranspose_mul_self]
    exact (max_pow_of_nonneg (norm_nonneg M) (norm_nonneg N) 2).symm
/-- The upper-left corner inclusion `inlNonUnitalStarAlgHom` preserves operator norms. -/
theorem norm_inlNonUnitalStarAlgHom {R : Type*} [Semiring R] [Module R A] (M : CStarMatrix m m A) :
    ‖inlNonUnitalStarAlgHom R n M‖ = ‖M‖ := by
  rw [inlNonUnitalStarAlgHom_apply, norm_blockSum, norm_zero, max_eq_left (norm_nonneg M)]
/-- The upper-left corner inclusion `inlNonUnitalStarAlgHom` is an isometry. -/
theorem isometry_inlNonUnitalStarAlgHom {R : Type*} [Semiring R] [Module R A] :
    Isometry (inlNonUnitalStarAlgHom R n (m := m) (A := A)) :=
  AddMonoidHomClass.isometry_of_norm _ norm_inlNonUnitalStarAlgHom
/-- The lower-right corner inclusion `inrNonUnitalStarAlgHom` preserves operator norms. -/
theorem norm_inrNonUnitalStarAlgHom {R : Type*} [Semiring R] [Module R A] (N : CStarMatrix n n A) :
    ‖inrNonUnitalStarAlgHom R m N‖ = ‖N‖ := by
  rw [inrNonUnitalStarAlgHom_apply, norm_blockSum, norm_zero, max_eq_right (norm_nonneg N)]
/-- The lower-right corner inclusion `inrNonUnitalStarAlgHom` is an isometry. -/
theorem isometry_inrNonUnitalStarAlgHom {R : Type*} [Semiring R] [Module R A] :
    Isometry (inrNonUnitalStarAlgHom R m (n := n) (A := A)) :=
  AddMonoidHomClass.isometry_of_norm _ norm_inrNonUnitalStarAlgHom
section
variable (M : CStarMatrix (m ⊕ o) (l ⊕ n) A)
/-- Extracting the upper-left block does not increase the operator norm. -/
theorem norm_toBlocks₁₁_le : ‖M.toBlocks₁₁‖ ≤ ‖M‖ := by
  classical
  let e : m → m ⊕ o → ℂ := fun i k => if k = .inl i then 1 else 0
  let f : l → l ⊕ n → ℂ := fun j k => if k = .inl j then 1 else 0
  have hcomp : M.toBlocks₁₁ = compress e f M := by
    ext i j
    simp [compress_apply, e, f, toBlocks₁₁_apply]
  rw [hcomp]
  exact norm_compress_le
    (fun t t' h => by simp [e, h.symm])
    (fun t => (Finset.sum_eq_single (.inl t) (fun _ _ h => by simp [e, h]) (by simp)).le.trans_eq
      (by simp [e]))
    (fun t t' h => by simp [f, h.symm])
    (fun t => (Finset.sum_eq_single (.inl t) (fun _ _ h => by simp [f, h]) (by simp)).le.trans_eq
      (by simp [f])) M
/-- Extracting the upper-right block does not increase the operator norm. -/
theorem norm_toBlocks₁₂_le : ‖M.toBlocks₁₂‖ ≤ ‖M‖ := by
  rw [toBlocks₁₂_eq_toBlocks₁₁_reindexₗ ℂ]
  exact (norm_toBlocks₁₁_le _).trans_eq (norm_reindexₗ ..)
/-- Extracting the lower-left block does not increase the operator norm. -/
theorem norm_toBlocks₂₁_le : ‖M.toBlocks₂₁‖ ≤ ‖M‖ := by
  rw [toBlocks₂₁_eq_toBlocks₁₁_reindexₗ ℂ]
  exact (norm_toBlocks₁₁_le _).trans_eq (norm_reindexₗ ..)
/-- Extracting the lower-right block does not increase the operator norm. -/
theorem norm_toBlocks₂₂_le : ‖M.toBlocks₂₂‖ ≤ ‖M‖ := by
  rw [toBlocks₂₂_eq_toBlocks₁₁_reindexₗ ℂ]
  exact (norm_toBlocks₁₁_le _).trans_eq (norm_reindexₗ ..)
end
/-- Operator norm bound for a four-block `CStarMatrix` via its diagonal and off-diagonal blocks. -/
theorem norm_fromBlocks_le (M₁₁ : CStarMatrix m l A) (M₁₂ : CStarMatrix m n A)
    (M₂₁ : CStarMatrix o l A) (M₂₂ : CStarMatrix o n A) :
    ‖fromBlocks M₁₁ M₁₂ M₂₁ M₂₂‖ ≤ max ‖M₁₁‖ ‖M₂₂‖ + max ‖M₁₂‖ ‖M₂₁‖ := by
  rw [fromBlocks_eq_blockSum_add_reindexₗ ℂ M₁₁ M₁₂ M₂₁ M₂₂]
  exact (norm_add_le _ _).trans (by simp [norm_reindexₗ])
end
/-- Finite block-diagonal amplification over a nonempty index type `k` is isometric. -/
@[simp] theorem norm_amplify [Fintype k] [DecidableEq k] [Nonempty k] (M : CStarMatrix m n A) :
    ‖amplify k M‖ = ‖M‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
  rw [← norm_conjTranspose_mul_self, amplify_conjTranspose, amplify_mul,
    ← amplifyNonUnitalStarAlgHom_apply (R := ℂ), NonUnitalStarAlgHom.norm_map
      (amplifyNonUnitalStarAlgHom ℂ k (n := n) (A := A)) amplifyNonUnitalStarAlgHom_injective _,
    norm_conjTranspose_mul_self]
/-- Finite block-diagonal amplification over any finite index type `k` is contractive. -/
theorem norm_amplify_le [Fintype k] [DecidableEq k] (M : CStarMatrix m n A) : ‖amplify k M‖ ≤ ‖M‖ :=
  (isEmpty_or_nonempty k).elim (fun _ => by rw [amplify_of_isEmpty, norm_zero]; exact norm_nonneg M)
    fun _ => (norm_amplify M).le
end Norms

section Continuity
variable {k l m n o X A : Type*} [TopologicalSpace X] [NonUnitalCStarAlgebra A]
/-- A four-block `CStarMatrix` family is continuous when each of its four blocks is continuous. -/
@[fun_prop] theorem _root_.Continuous.cstarMatrix_fromBlocks {f₁₁ : X → CStarMatrix m l A}
    {f₁₂ : X → CStarMatrix m n A} {f₂₁ : X → CStarMatrix o l A} {f₂₂ : X → CStarMatrix o n A}
    (hf₁₁ : Continuous f₁₁) (hf₁₂ : Continuous f₁₂) (hf₂₁ : Continuous f₂₁)
    (hf₂₂ : Continuous f₂₂) : Continuous fun x => fromBlocks (f₁₁ x) (f₁₂ x) (f₂₁ x) (f₂₂ x) :=
  continuous_ofMatrix.comp <| Continuous.matrix_fromBlocks
    (continuous_ofMatrix_symm.comp hf₁₁) (continuous_ofMatrix_symm.comp hf₁₂)
    (continuous_ofMatrix_symm.comp hf₂₁) (continuous_ofMatrix_symm.comp hf₂₂)
section
variable {f : X → CStarMatrix (m ⊕ o) (l ⊕ n) A} (hf : Continuous f)
include hf
/-- Extracting the upper-left block `toBlocks₁₁` of a continuous family is continuous. -/
@[fun_prop] theorem _root_.Continuous.cstarMatrix_toBlocks₁₁ :
    Continuous fun x => (f x).toBlocks₁₁ :=
  continuous_ofMatrix.comp <| (continuous_ofMatrix_symm.comp hf).matrix_submatrix .inl .inl
/-- Extracting the upper-right block `toBlocks₁₂` of a continuous family is continuous. -/
@[fun_prop] theorem _root_.Continuous.cstarMatrix_toBlocks₁₂ :
    Continuous fun x => (f x).toBlocks₁₂ :=
  continuous_ofMatrix.comp <| (continuous_ofMatrix_symm.comp hf).matrix_submatrix .inl .inr
/-- Extracting the lower-left block `toBlocks₂₁` of a continuous family is continuous. -/
@[fun_prop] theorem _root_.Continuous.cstarMatrix_toBlocks₂₁ :
    Continuous fun x => (f x).toBlocks₂₁ :=
  continuous_ofMatrix.comp <| (continuous_ofMatrix_symm.comp hf).matrix_submatrix .inr .inl
/-- Extracting the lower-right block `toBlocks₂₂` of a continuous family is continuous. -/
@[fun_prop] theorem _root_.Continuous.cstarMatrix_toBlocks₂₂ :
    Continuous fun x => (f x).toBlocks₂₂ :=
  continuous_ofMatrix.comp <| (continuous_ofMatrix_symm.comp hf).matrix_submatrix .inr .inr
end
/-- A row-stacked `CStarMatrix` family is continuous when both row blocks are continuous. -/
@[fun_prop] theorem _root_.Continuous.cstarMatrix_fromRows {f₁ : X → CStarMatrix m l A}
    {f₂ : X → CStarMatrix o l A} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) :
    Continuous fun x => fromRows (f₁ x) (f₂ x) :=
  continuous_iff.mpr fun i j => match i with
    | .inl i => by simpa only [fromRows_apply_inl] using continuous_iff.mp hf₁ i j
    | .inr i => by simpa only [fromRows_apply_inr] using continuous_iff.mp hf₂ i j
section
variable {f : X → CStarMatrix (m ⊕ o) l A} (hf : Continuous f)
include hf
/-- Extracting the upper row block `toRows₁` of a continuous family is continuous. -/
@[fun_prop] theorem _root_.Continuous.cstarMatrix_toRows₁ : Continuous fun x => (f x).toRows₁ :=
  continuous_iff.mpr fun i j => by simpa only [toRows₁_apply] using continuous_iff.mp hf (.inl i) j
/-- Extracting the lower row block `toRows₂` of a continuous family is continuous. -/
@[fun_prop] theorem _root_.Continuous.cstarMatrix_toRows₂ : Continuous fun x => (f x).toRows₂ :=
  continuous_iff.mpr fun i j => by simpa only [toRows₂_apply] using continuous_iff.mp hf (.inr i) j
end
/-- A column-stacked `CStarMatrix` family is continuous when both column blocks are continuous. -/
@[fun_prop] theorem _root_.Continuous.cstarMatrix_fromCols {f₁ : X → CStarMatrix m l A}
    {f₂ : X → CStarMatrix m n A} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) :
    Continuous fun x => fromCols (f₁ x) (f₂ x) :=
  continuous_iff.mpr fun i j => match j with
    | .inl j => by simpa only [fromCols_apply_inl] using continuous_iff.mp hf₁ i j
    | .inr j => by simpa only [fromCols_apply_inr] using continuous_iff.mp hf₂ i j
section
variable {f : X → CStarMatrix m (l ⊕ n) A} (hf : Continuous f)
include hf
/-- Extracting the left column block `toCols₁` of a continuous family is continuous. -/
@[fun_prop] theorem _root_.Continuous.cstarMatrix_toCols₁ : Continuous fun x => (f x).toCols₁ :=
  continuous_iff.mpr fun i j => by simpa only [toCols₁_apply] using continuous_iff.mp hf i (.inl j)
/-- Extracting the right column block `toCols₂` of a continuous family is continuous. -/
@[fun_prop] theorem _root_.Continuous.cstarMatrix_toCols₂ : Continuous fun x => (f x).toCols₂ :=
  continuous_iff.mpr fun i j => by simpa only [toCols₂_apply] using continuous_iff.mp hf i (.inr j)
end
/-- A block-diagonal `CStarMatrix` family is continuous when both diagonal blocks are continuous. -/
@[fun_prop] theorem _root_.Continuous.cstarMatrix_blockSum {f : X → CStarMatrix m l A}
    {g : X → CStarMatrix o n A} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => blockSum (f x) (g x) :=
  hf.cstarMatrix_fromBlocks continuous_const continuous_const hg
/-- Finite block-diagonal amplification of a continuous `CStarMatrix` family is continuous. -/
@[fun_prop] theorem _root_.Continuous.cstarMatrix_amplify [DecidableEq k]
    {f : X → CStarMatrix m n A} (hf : Continuous f) : Continuous fun x => amplify k (f x) :=
  continuous_ofMatrix.comp <|
    (Continuous.matrix_blockDiagonal (continuous_pi fun _ : k =>
      continuous_ofMatrix_symm.comp hf)).matrix_submatrix _ _
end Continuity
end CStarMatrix
