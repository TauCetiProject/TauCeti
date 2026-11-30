/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CStarMatrix.Rectangular
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Block matrices, corner embeddings, and block operator norms on `CStarMatrix`

Building on the rectangular `CStarMatrix` calculus, this file develops `2 × 2` block matrices and
standard corner `⋆`-algebra embeddings for `CStarMatrix`:

* Block matrices `CStarMatrix.fromBlocks`, block projections `CStarMatrix.toBlocks₁₁`,
  `CStarMatrix.toBlocks₁₂`, `CStarMatrix.toBlocks₂₁`, `CStarMatrix.toBlocks₂₂`, their algebraic
  and star operations, block-diagonal characterizations of idempotents, star projections,
  self-adjointness, and unitary membership, and reindexing under `Equiv.sumCongr`,
  `Equiv.sumComm`, and `Equiv.sumAssoc`.
* Block-diagonal `⋆`-algebra embedding `CStarMatrix.blockDiagNonUnitalStarAlgHom`, corner
  embeddings `CStarMatrix.inl` and `CStarMatrix.inr`, and block-diagonal assembly
  `CStarMatrix.fromBlocks_diagonal` of `CStarMatrix.diagonal`.
* Exact operator-norm formulas `‖fromBlocks M 0 0 N‖ = max ‖M‖ ‖N‖` and
  `‖fromBlocks 0 M N 0‖ = max ‖M‖ ‖N‖` for arbitrary rectangular blocks `M` and `N`, together with
  isometry lemmas for `inl` and `inr`. Because these corner maps pad matrices with zero blocks
  while preserving projections and operator-norm distances, they provide the isometric embeddings
  used for projection stabilization in the norm topology.

## Main declarations

* `CStarMatrix.fromBlocks`: `2 × 2` block matrices in `CStarMatrix (n ⊕ o) (l ⊕ m) A`.
* `CStarMatrix.toBlocks₁₁`, `CStarMatrix.toBlocks₁₂`, `CStarMatrix.toBlocks₂₁`,
  `CStarMatrix.toBlocks₂₂`, `CStarMatrix.fromBlocks_toBlocks`: extracting and reconstructing the
  four blocks of a `(n ⊕ o) × (l ⊕ m)` `CStarMatrix`.
* `CStarMatrix.isIdempotentElem_fromBlocks_zero₁₂_zero₂₁_iff`,
  `CStarMatrix.isStarProjection_fromBlocks_zero₁₂_zero₂₁_iff`,
  `CStarMatrix.fromBlocks_zero₁₂_zero₂₁_mem_unitary_iff`: block-diagonal characterizations of
  idempotents, star projections, and unitaries.
* `CStarMatrix.blockDiagNonUnitalStarAlgHom`: `⋆`-algebra embedding `(M, N) ↦ fromBlocks M 0 0 N`.
* `CStarMatrix.inl`, `CStarMatrix.inr`: isometric `⋆`-algebra corner embeddings.
* `CStarMatrix.fromBlocks_diagonal`: block-diagonal assembly of `CStarMatrix.diagonal` via
  `Sum.elim`.
* `CStarMatrix.norm_fromBlocks_zero₁₂_zero₂₁`, `CStarMatrix.norm_fromBlocks_zero₁₁_zero₂₂`: exact
  operator-norm formulas `max ‖M‖ ‖N‖` for diagonal and anti-diagonal `2 × 2` block matrices.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., §3.1 and §4.1.
* M. Rørdam, F. Larsen, and N. Laustsen, *An Introduction to K-Theory for C⋆-Algebras*, Chapter 2.
-/

public section

open scoped Matrix

namespace CStarMatrix

section FromBlocks

variable {k l m n o p q r R A B : Type*}

/-- Assemble four `CStarMatrix` blocks into a `(n ⊕ o) × (l ⊕ m)` matrix. -/
def fromBlocks (M₁₁ : CStarMatrix n l A) (M₁₂ : CStarMatrix n m A)
    (M₂₁ : CStarMatrix o l A) (M₂₂ : CStarMatrix o m A) : CStarMatrix (n ⊕ o) (l ⊕ m) A :=
  ofMatrix (Matrix.fromBlocks (ofMatrix.symm M₁₁) (ofMatrix.symm M₁₂)
    (ofMatrix.symm M₂₁) (ofMatrix.symm M₂₂))

/-- Reading `fromBlocks` as an ordinary `Matrix` yields `Matrix.fromBlocks`. -/
@[simp] theorem ofMatrix_symm_fromBlocks (M₁₁ : CStarMatrix n l A) (M₁₂ : CStarMatrix n m A)
    (M₂₁ : CStarMatrix o l A) (M₂₂ : CStarMatrix o m A) :
    ofMatrix.symm (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂) =
      Matrix.fromBlocks (ofMatrix.symm M₁₁) (ofMatrix.symm M₁₂)
        (ofMatrix.symm M₂₁) (ofMatrix.symm M₂₂) := (rfl)

/-- `ofMatrix` transports `Matrix.fromBlocks` to `CStarMatrix.fromBlocks`. -/
@[simp] theorem of_fromBlocks (M₁₁ : Matrix n l A) (M₁₂ : Matrix n m A)
    (M₂₁ : Matrix o l A) (M₂₂ : Matrix o m A) :
    ofMatrix (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂) =
      fromBlocks (ofMatrix M₁₁) (ofMatrix M₁₂) (ofMatrix M₂₁) (ofMatrix M₂₂) := (rfl)

@[simp] theorem fromBlocks_apply₁₁ (M₁₁ : CStarMatrix n l A) (M₁₂ : CStarMatrix n m A)
    (M₂₁ : CStarMatrix o l A) (M₂₂ : CStarMatrix o m A) (i : n) (j : l) :
    fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ (Sum.inl i) (Sum.inl j) = M₁₁ i j := (rfl)

@[simp] theorem fromBlocks_apply₁₂ (M₁₁ : CStarMatrix n l A) (M₁₂ : CStarMatrix n m A)
    (M₂₁ : CStarMatrix o l A) (M₂₂ : CStarMatrix o m A) (i : n) (j : m) :
    fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ (Sum.inl i) (Sum.inr j) = M₁₂ i j := (rfl)

@[simp] theorem fromBlocks_apply₂₁ (M₁₁ : CStarMatrix n l A) (M₁₂ : CStarMatrix n m A)
    (M₂₁ : CStarMatrix o l A) (M₂₂ : CStarMatrix o m A) (i : o) (j : l) :
    fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ (Sum.inr i) (Sum.inl j) = M₂₁ i j := (rfl)

@[simp] theorem fromBlocks_apply₂₂ (M₁₁ : CStarMatrix n l A) (M₁₂ : CStarMatrix n m A)
    (M₂₁ : CStarMatrix o l A) (M₂₂ : CStarMatrix o m A) (i : o) (j : m) :
    fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ (Sum.inr i) (Sum.inr j) = M₂₂ i j := (rfl)

/-- Top-left block of a `(n ⊕ o) × (l ⊕ m)` `CStarMatrix`. -/
def toBlocks₁₁ (M : CStarMatrix (n ⊕ o) (l ⊕ m) A) : CStarMatrix n l A :=
  ofMatrix (ofMatrix.symm M).toBlocks₁₁

/-- Top-right block of a `(n ⊕ o) × (l ⊕ m)` `CStarMatrix`. -/
def toBlocks₁₂ (M : CStarMatrix (n ⊕ o) (l ⊕ m) A) : CStarMatrix n m A :=
  ofMatrix (ofMatrix.symm M).toBlocks₁₂

/-- Bottom-left block of a `(n ⊕ o) × (l ⊕ m)` `CStarMatrix`. -/
def toBlocks₂₁ (M : CStarMatrix (n ⊕ o) (l ⊕ m) A) : CStarMatrix o l A :=
  ofMatrix (ofMatrix.symm M).toBlocks₂₁

/-- Bottom-right block of a `(n ⊕ o) × (l ⊕ m)` `CStarMatrix`. -/
def toBlocks₂₂ (M : CStarMatrix (n ⊕ o) (l ⊕ m) A) : CStarMatrix o m A :=
  ofMatrix (ofMatrix.symm M).toBlocks₂₂

@[simp] theorem ofMatrix_symm_toBlocks₁₁ (M : CStarMatrix (n ⊕ o) (l ⊕ m) A) :
    ofMatrix.symm M.toBlocks₁₁ = (ofMatrix.symm M).toBlocks₁₁ := (rfl)

@[simp] theorem ofMatrix_symm_toBlocks₁₂ (M : CStarMatrix (n ⊕ o) (l ⊕ m) A) :
    ofMatrix.symm M.toBlocks₁₂ = (ofMatrix.symm M).toBlocks₁₂ := (rfl)

@[simp] theorem ofMatrix_symm_toBlocks₂₁ (M : CStarMatrix (n ⊕ o) (l ⊕ m) A) :
    ofMatrix.symm M.toBlocks₂₁ = (ofMatrix.symm M).toBlocks₂₁ := (rfl)

@[simp] theorem ofMatrix_symm_toBlocks₂₂ (M : CStarMatrix (n ⊕ o) (l ⊕ m) A) :
    ofMatrix.symm M.toBlocks₂₂ = (ofMatrix.symm M).toBlocks₂₂ := (rfl)

@[simp] theorem toBlocks₁₁_apply (M : CStarMatrix (n ⊕ o) (l ⊕ m) A) (i : n) (j : l) :
    M.toBlocks₁₁ i j = M (Sum.inl i) (Sum.inl j) := (rfl)

@[simp] theorem toBlocks₁₂_apply (M : CStarMatrix (n ⊕ o) (l ⊕ m) A) (i : n) (j : m) :
    M.toBlocks₁₂ i j = M (Sum.inl i) (Sum.inr j) := (rfl)

@[simp] theorem toBlocks₂₁_apply (M : CStarMatrix (n ⊕ o) (l ⊕ m) A) (i : o) (j : l) :
    M.toBlocks₂₁ i j = M (Sum.inr i) (Sum.inl j) := (rfl)

@[simp] theorem toBlocks₂₂_apply (M : CStarMatrix (n ⊕ o) (l ⊕ m) A) (i : o) (j : m) :
    M.toBlocks₂₂ i j = M (Sum.inr i) (Sum.inr j) := (rfl)

@[simp] theorem toBlocks_fromBlocks₁₁ (M₁₁ : CStarMatrix n l A) (M₁₂ : CStarMatrix n m A)
    (M₂₁ : CStarMatrix o l A) (M₂₂ : CStarMatrix o m A) :
    (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).toBlocks₁₁ = M₁₁ :=
  ofMatrix.symm.injective <| by
    simp only [ofMatrix_symm_toBlocks₁₁, ofMatrix_symm_fromBlocks, Matrix.toBlocks_fromBlocks₁₁]

@[simp] theorem toBlocks_fromBlocks₁₂ (M₁₁ : CStarMatrix n l A) (M₁₂ : CStarMatrix n m A)
    (M₂₁ : CStarMatrix o l A) (M₂₂ : CStarMatrix o m A) :
    (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).toBlocks₁₂ = M₁₂ :=
  ofMatrix.symm.injective <| by
    simp only [ofMatrix_symm_toBlocks₁₂, ofMatrix_symm_fromBlocks, Matrix.toBlocks_fromBlocks₁₂]

@[simp] theorem toBlocks_fromBlocks₂₁ (M₁₁ : CStarMatrix n l A) (M₁₂ : CStarMatrix n m A)
    (M₂₁ : CStarMatrix o l A) (M₂₂ : CStarMatrix o m A) :
    (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).toBlocks₂₁ = M₂₁ :=
  ofMatrix.symm.injective <| by
    simp only [ofMatrix_symm_toBlocks₂₁, ofMatrix_symm_fromBlocks, Matrix.toBlocks_fromBlocks₂₁]

@[simp] theorem toBlocks_fromBlocks₂₂ (M₁₁ : CStarMatrix n l A) (M₁₂ : CStarMatrix n m A)
    (M₂₁ : CStarMatrix o l A) (M₂₂ : CStarMatrix o m A) :
    (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).toBlocks₂₂ = M₂₂ :=
  ofMatrix.symm.injective <| by
    simp only [ofMatrix_symm_toBlocks₂₂, ofMatrix_symm_fromBlocks, Matrix.toBlocks_fromBlocks₂₂]

/-- A `(n ⊕ o) × (l ⊕ m)` `CStarMatrix` is reconstructed from its four `toBlocks` blocks. -/
@[simp] theorem fromBlocks_toBlocks (M : CStarMatrix (n ⊕ o) (l ⊕ m) A) :
    fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ = M :=
  ofMatrix.symm.injective (Matrix.fromBlocks_toBlocks (ofMatrix.symm M))

@[simp] theorem fromBlocks_inj {M₁₁ N₁₁ : CStarMatrix n l A} {M₁₂ N₁₂ : CStarMatrix n m A}
    {M₂₁ N₂₁ : CStarMatrix o l A} {M₂₂ N₂₂ : CStarMatrix o m A} :
    fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ = fromBlocks N₁₁ N₁₂ N₂₁ N₂₂ ↔
      M₁₁ = N₁₁ ∧ M₁₂ = N₁₂ ∧ M₂₁ = N₂₁ ∧ M₂₂ = N₂₂ := by
  simp only [← ofMatrix.symm.injective.eq_iff, ofMatrix_symm_fromBlocks, Matrix.fromBlocks_inj]

@[simp] theorem fromBlocks_zero [Zero A] :
    fromBlocks (0 : CStarMatrix n l A) (0 : CStarMatrix n m A)
      (0 : CStarMatrix o l A) (0 : CStarMatrix o m A) = 0 :=
  ofMatrix.symm.injective
    (by simp only [ofMatrix_symm_fromBlocks, ofMatrix_symm_zero, Matrix.fromBlocks_zero])

@[simp] theorem fromBlocks_one [DecidableEq l] [DecidableEq m] [Zero A] [One A] :
    fromBlocks (1 : CStarMatrix l l A) 0 0 (1 : CStarMatrix m m A) = 1 :=
  ofMatrix.symm.injective (by
    simp only [ofMatrix_symm_fromBlocks, ofMatrix_symm_one, ofMatrix_symm_zero,
      Matrix.fromBlocks_one])

theorem fromBlocks_add [Add A] (M₁₁ N₁₁ : CStarMatrix n l A) (M₁₂ N₁₂ : CStarMatrix n m A)
    (M₂₁ N₂₁ : CStarMatrix o l A) (M₂₂ N₂₂ : CStarMatrix o m A) :
    fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ + fromBlocks N₁₁ N₁₂ N₂₁ N₂₂ =
      fromBlocks (M₁₁ + N₁₁) (M₁₂ + N₁₂) (M₂₁ + N₂₁) (M₂₂ + N₂₂) :=
  ofMatrix.symm.injective
    (by simp only [ofMatrix_symm_add, ofMatrix_symm_fromBlocks, Matrix.fromBlocks_add])

theorem fromBlocks_neg [Neg A] (M₁₁ : CStarMatrix n l A) (M₁₂ : CStarMatrix n m A)
    (M₂₁ : CStarMatrix o l A) (M₂₂ : CStarMatrix o m A) :
    -fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ = fromBlocks (-M₁₁) (-M₁₂) (-M₂₁) (-M₂₂) :=
  ofMatrix.symm.injective
    (by simp only [ofMatrix_symm_neg, ofMatrix_symm_fromBlocks, Matrix.fromBlocks_neg])

theorem fromBlocks_sub [Sub A] (M₁₁ N₁₁ : CStarMatrix n l A) (M₁₂ N₁₂ : CStarMatrix n m A)
    (M₂₁ N₂₁ : CStarMatrix o l A) (M₂₂ N₂₂ : CStarMatrix o m A) :
    fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ - fromBlocks N₁₁ N₁₂ N₂₁ N₂₂ =
      fromBlocks (M₁₁ - N₁₁) (M₁₂ - N₁₂) (M₂₁ - N₂₁) (M₂₂ - N₂₂) := by
  ext (_ | _) (_ | _) <;> simp

theorem fromBlocks_smul [SMul R A] (c : R) (M₁₁ : CStarMatrix n l A) (M₁₂ : CStarMatrix n m A)
    (M₂₁ : CStarMatrix o l A) (M₂₂ : CStarMatrix o m A) :
    c • fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ = fromBlocks (c • M₁₁) (c • M₁₂) (c • M₂₁) (c • M₂₂) :=
  ofMatrix.symm.injective
    (by simp only [ofMatrix_symm_smul, ofMatrix_symm_fromBlocks, Matrix.fromBlocks_smul])

/-- Multiplying compatible `2 × 2` block `CStarMatrix` values acts by block row-by-column
multiplication. -/
theorem fromBlocks_multiply [Fintype l] [Fintype m] [NonUnitalNonAssocSemiring A]
    (M₁₁ : CStarMatrix n l A) (M₁₂ : CStarMatrix n m A)
    (M₂₁ : CStarMatrix o l A) (M₂₂ : CStarMatrix o m A)
    (N₁₁ : CStarMatrix l p A) (N₁₂ : CStarMatrix l q A)
    (N₂₁ : CStarMatrix m p A) (N₂₂ : CStarMatrix m q A) :
    fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ * fromBlocks N₁₁ N₁₂ N₂₁ N₂₂ =
      fromBlocks (M₁₁ * N₁₁ + M₁₂ * N₂₁) (M₁₁ * N₁₂ + M₁₂ * N₂₂)
        (M₂₁ * N₁₁ + M₂₂ * N₂₁) (M₂₁ * N₁₂ + M₂₂ * N₂₂) :=
  ofMatrix.symm.injective (by
    simp only [ofMatrix_symm_mul, ofMatrix_symm_fromBlocks, ofMatrix_symm_add,
      Matrix.fromBlocks_multiply])

theorem fromBlocks_map (M₁₁ : CStarMatrix n l A) (M₁₂ : CStarMatrix n m A)
    (M₂₁ : CStarMatrix o l A) (M₂₂ : CStarMatrix o m A) (f : A → B) :
    (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).map f =
      fromBlocks (M₁₁.map f) (M₁₂.map f) (M₂₁.map f) (M₂₂.map f) := by
  ext (_ | _) (_ | _) <;> simp [map_apply]

theorem fromBlocks_transpose (M₁₁ : CStarMatrix n l A) (M₁₂ : CStarMatrix n m A)
    (M₂₁ : CStarMatrix o l A) (M₂₂ : CStarMatrix o m A) :
    (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).transpose =
      fromBlocks M₁₁.transpose M₂₁.transpose M₁₂.transpose M₂₂.transpose := by
  ext (_ | _) (_ | _) <;> simp [transpose_apply]

/-- The conjugate transpose of a rectangular `2 × 2` block `CStarMatrix` swaps the off-diagonal
blocks and conjugate-transposes all four blocks. -/
theorem fromBlocks_conjTranspose [Star A] (M₁₁ : CStarMatrix n l A) (M₁₂ : CStarMatrix n m A)
    (M₂₁ : CStarMatrix o l A) (M₂₂ : CStarMatrix o m A) :
    (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).conjTranspose =
      fromBlocks M₁₁.conjTranspose M₂₁.conjTranspose M₁₂.conjTranspose M₂₂.conjTranspose :=
  ofMatrix.symm.injective (by
    simp only [ofMatrix_symm_conjTranspose, ofMatrix_symm_fromBlocks,
      Matrix.fromBlocks_conjTranspose])

/-- `star` of a square `2 × 2` block `CStarMatrix` applies `star` to each diagonal block and swaps
the off-diagonal blocks while conjugate-transposing them. -/
theorem star_fromBlocks [Star A] (M₁₁ : CStarMatrix m m A) (M₁₂ : CStarMatrix m n A)
    (M₂₁ : CStarMatrix n m A) (M₂₂ : CStarMatrix n n A) :
    star (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂) =
      fromBlocks (star M₁₁) M₂₁.conjTranspose M₁₂.conjTranspose (star M₂₂) :=
  fromBlocks_conjTranspose M₁₁ M₁₂ M₂₁ M₂₂

/-- A square `2 × 2` block `CStarMatrix` is self-adjoint iff its diagonal blocks are self-adjoint
and its off-diagonal blocks are conjugate transposes of each other. -/
theorem isSelfAdjoint_fromBlocks_iff [InvolutiveStar A]
    {M₁₁ : CStarMatrix m m A} {M₁₂ : CStarMatrix m n A}
    {M₂₁ : CStarMatrix n m A} {M₂₂ : CStarMatrix n n A} :
    IsSelfAdjoint (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂) ↔
      IsSelfAdjoint M₁₁ ∧ M₁₂.conjTranspose = M₂₁ ∧ IsSelfAdjoint M₂₂ := by
  rw [IsSelfAdjoint, star_fromBlocks, fromBlocks_inj]
  exact ⟨fun ⟨h₁₁, _, h₂₁, h₂₂⟩ ↦ ⟨h₁₁, h₂₁, h₂₂⟩,
    fun ⟨h₁₁, h₂₁, h₂₂⟩ ↦ ⟨h₁₁, by simp [← h₂₁], h₂₁, h₂₂⟩⟩

/-- A block-diagonal `CStarMatrix` is self-adjoint iff both diagonal blocks are self-adjoint. -/
@[simp] theorem isSelfAdjoint_fromBlocks_zero₁₂_zero₂₁ [AddMonoid A] [StarAddMonoid A]
    {M : CStarMatrix m m A} {N : CStarMatrix n n A} :
    IsSelfAdjoint (fromBlocks M 0 0 N) ↔ IsSelfAdjoint M ∧ IsSelfAdjoint N := by
  simp [isSelfAdjoint_fromBlocks_iff]

/-- A block-diagonal `CStarMatrix` is idempotent iff both diagonal blocks are idempotent. -/
@[simp] theorem isIdempotentElem_fromBlocks_zero₁₂_zero₂₁_iff [Fintype m] [Fintype n]
    [NonUnitalNonAssocSemiring A] {e : CStarMatrix m m A} {f : CStarMatrix n n A} :
    IsIdempotentElem (fromBlocks e 0 0 f) ↔ IsIdempotentElem e ∧ IsIdempotentElem f := by
  simp only [IsIdempotentElem, fromBlocks_multiply, CStarMatrix.mul_zero, CStarMatrix.zero_mul,
    add_zero, zero_add, fromBlocks_inj, true_and]

/-- A block-diagonal `CStarMatrix` is a star projection iff both diagonal blocks are star
projections. -/
@[simp] theorem isStarProjection_fromBlocks_zero₁₂_zero₂₁_iff [Fintype m] [Fintype n]
    [NonUnitalNonAssocSemiring A] [StarAddMonoid A]
    {p : CStarMatrix m m A} {q : CStarMatrix n n A} :
    IsStarProjection (fromBlocks p 0 0 q) ↔ IsStarProjection p ∧ IsStarProjection q := by
  simp only [isStarProjection_iff, isIdempotentElem_fromBlocks_zero₁₂_zero₂₁_iff,
    isSelfAdjoint_fromBlocks_zero₁₂_zero₂₁]
  exact and_and_and_comm

/-- A block-diagonal `CStarMatrix` is unitary iff both diagonal blocks are unitary. -/
@[simp] theorem fromBlocks_zero₁₂_zero₂₁_mem_unitary_iff [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Semiring A] [StarRing A]
    {u : CStarMatrix m m A} {v : CStarMatrix n n A} :
    fromBlocks u 0 0 v ∈ unitary (CStarMatrix (m ⊕ n) (m ⊕ n) A) ↔
      u ∈ unitary (CStarMatrix m m A) ∧ v ∈ unitary (CStarMatrix n n A) := by
  simp only [Unitary.mem_iff, star_fromBlocks, conjTranspose_zero, fromBlocks_multiply,
    CStarMatrix.mul_zero, CStarMatrix.zero_mul, add_zero, zero_add, ← fromBlocks_one,
    fromBlocks_inj, true_and]
  exact and_and_and_comm

/-- Reindexing rows and columns by `Equiv.sumCongr` acts blockwise on `fromBlocks`. -/
@[simp] theorem reindexₗ_sumCongr_fromBlocks [Semiring R] [AddCommMonoid A] [Module R A]
    (e₁ : n ≃ p) (e₂ : o ≃ q) (f₁ : l ≃ k) (f₂ : m ≃ r)
    (M₁₁ : CStarMatrix n l A) (M₁₂ : CStarMatrix n m A)
    (M₂₁ : CStarMatrix o l A) (M₂₂ : CStarMatrix o m A) :
    reindexₗ R A (e₁.sumCongr e₂) (f₁.sumCongr f₂) (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂) =
      fromBlocks (reindexₗ R A e₁ f₁ M₁₁) (reindexₗ R A e₁ f₂ M₁₂)
        (reindexₗ R A e₂ f₁ M₂₁) (reindexₗ R A e₂ f₂ M₂₂) := by
  apply ofMatrix.symm.injective
  have hs₁ : ⇑(e₁.symm.sumCongr e₂.symm) = Sum.map e₁.symm e₂.symm :=
    funext (Equiv.sumCongr_apply _ _)
  have hs₂ : ⇑(f₁.symm.sumCongr f₂.symm) = Sum.map f₁.symm f₂.symm :=
    funext (Equiv.sumCongr_apply _ _)
  simp only [ofMatrix_symm_reindexₗ, ofMatrix_symm_fromBlocks, Matrix.reindex_apply,
    Equiv.sumCongr_symm, hs₁, hs₂, Matrix.fromBlocks_submatrix_sumMap]

/-- Square `reindexₐ` by `Equiv.sumCongr` acts blockwise on `fromBlocks`. -/
@[simp] theorem reindexₐ_sumCongr_fromBlocks [Fintype l] [Fintype m] [Fintype n] [Fintype o]
    [Semiring R] [AddCommMonoid A] [Mul A] [Module R A] [Star A] (e₁ : l ≃ n) (e₂ : m ≃ o)
    (M₁₁ : CStarMatrix l l A) (M₁₂ : CStarMatrix l m A)
    (M₂₁ : CStarMatrix m l A) (M₂₂ : CStarMatrix m m A) :
    reindexₐ R A (e₁.sumCongr e₂) (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂) =
      fromBlocks (reindexₐ R A e₁ M₁₁) (reindexₗ R A e₁ e₂ M₁₂)
        (reindexₗ R A e₂ e₁ M₂₁) (reindexₐ R A e₂ M₂₂) := by
  rw [← reindexₗ_eq_reindexₐ, reindexₗ_sumCongr_fromBlocks, reindexₗ_eq_reindexₐ,
    reindexₗ_eq_reindexₐ]

/-- Reindexing by `Equiv.sumComm` swaps the two diagonal and two off-diagonal blocks. -/
@[simp] theorem reindexₐ_sumComm_fromBlocks [Fintype m] [Fintype n]
    [Semiring R] [AddCommMonoid A] [Mul A] [Module R A] [Star A]
    (M₁₁ : CStarMatrix m m A) (M₁₂ : CStarMatrix m n A)
    (M₂₁ : CStarMatrix n m A) (M₂₂ : CStarMatrix n n A) :
    reindexₐ R A (Equiv.sumComm m n) (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂) = fromBlocks M₂₂ M₂₁ M₁₂ M₁₁ := by
  apply ofMatrix.symm.injective
  rw [← reindexₗ_eq_reindexₐ, ofMatrix_symm_reindexₗ, ofMatrix_symm_fromBlocks,
    ofMatrix_symm_fromBlocks, Matrix.reindex_apply, Equiv.sumComm_symm, Equiv.sumComm_apply,
    Matrix.fromBlocks_submatrix_sum_swap_sum_swap]

/-- Reindexing a nested three-block diagonal matrix by `Equiv.sumAssoc` reassociates the blocks. -/
@[simp] theorem reindexₐ_sumAssoc_fromBlocks [Fintype l] [Fintype m] [Fintype n]
    [Semiring R] [AddCommMonoid A] [Mul A] [Module R A] [Star A]
    (L : CStarMatrix l l A) (M : CStarMatrix m m A) (N : CStarMatrix n n A) :
    reindexₐ R A (Equiv.sumAssoc l m n) (fromBlocks (fromBlocks L 0 0 M) 0 0 N) =
      fromBlocks L 0 0 (fromBlocks M 0 0 N) := by
  apply ofMatrix.symm.injective
  rw [← reindexₗ_eq_reindexₐ, ofMatrix_symm_reindexₗ]
  ext (_ | (_ | _)) (_ | (_ | _)) <;> simp [Matrix.reindex_apply]

/-- Assembling two diagonal `CStarMatrix` blocks via `fromBlocks` produces the diagonal matrix
indexed by `Sum.elim`. -/
@[simp] theorem fromBlocks_diagonal [DecidableEq l] [DecidableEq m] [Zero A]
    (d₁ : l → A) (d₂ : m → A) :
    fromBlocks (diagonal d₁) 0 0 (diagonal d₂) = diagonal (Sum.elim d₁ d₂) := by
  apply ofMatrix.symm.injective
  simp [Matrix.fromBlocks_diagonal]

end FromBlocks

section CornerAndBlockNorm

variable {l m n o R A : Type*}

/-- Block-diagonal inclusion of `CStarMatrix m m A × CStarMatrix n n A` into
`CStarMatrix (m ⊕ n) (m ⊕ n) A` as a non-unital `⋆`-algebra homomorphism. -/
def blockDiagNonUnitalStarAlgHom [Fintype m] [Fintype n] [Monoid R]
    [NonUnitalNonAssocSemiring A] [DistribMulAction R A] [StarAddMonoid A] :
    CStarMatrix m m A × CStarMatrix n n A →⋆ₙₐ[R] CStarMatrix (m ⊕ n) (m ⊕ n) A where
  toFun x := fromBlocks x.1 0 0 x.2
  map_smul' c x := by simp [fromBlocks_smul]
  map_zero' := fromBlocks_zero
  map_add' x y := by simp [fromBlocks_add]
  map_mul' x y := by simp [fromBlocks_multiply]
  map_star' x := by simp [star_fromBlocks]

@[simp] theorem blockDiagNonUnitalStarAlgHom_apply [Fintype m] [Fintype n] [Monoid R]
    [NonUnitalNonAssocSemiring A] [DistribMulAction R A] [StarAddMonoid A]
    (x : CStarMatrix m m A × CStarMatrix n n A) :
    blockDiagNonUnitalStarAlgHom (R := R) x = fromBlocks x.1 0 0 x.2 := (rfl)

theorem blockDiagNonUnitalStarAlgHom_injective [Fintype m] [Fintype n] [Monoid R]
    [NonUnitalNonAssocSemiring A] [DistribMulAction R A] [StarAddMonoid A] :
    Function.Injective (blockDiagNonUnitalStarAlgHom (m := m) (n := n) (R := R) (A := A)) := by
  rintro ⟨M₁, N₁⟩ ⟨M₂, N₂⟩ h; simpa [Prod.ext_iff] using h

/-- Upper-left corner embedding `M ↦ fromBlocks M 0 0 0`. -/
def inl [Fintype m] [Fintype n] [Monoid R]
    [NonUnitalNonAssocSemiring A] [DistribMulAction R A] [StarAddMonoid A] :
    CStarMatrix m m A →⋆ₙₐ[R] CStarMatrix (m ⊕ n) (m ⊕ n) A :=
  blockDiagNonUnitalStarAlgHom.comp (NonUnitalStarAlgHom.inl R _ _)

@[simp] theorem inl_apply [Fintype m] [Fintype n] [Monoid R]
    [NonUnitalNonAssocSemiring A] [DistribMulAction R A] [StarAddMonoid A]
    (M : CStarMatrix m m A) :
    inl (n := n) (R := R) M = fromBlocks M 0 0 0 := (rfl)

/-- Lower-right corner embedding `N ↦ fromBlocks 0 0 0 N`. -/
def inr [Fintype m] [Fintype n] [Monoid R]
    [NonUnitalNonAssocSemiring A] [DistribMulAction R A] [StarAddMonoid A] :
    CStarMatrix n n A →⋆ₙₐ[R] CStarMatrix (m ⊕ n) (m ⊕ n) A :=
  blockDiagNonUnitalStarAlgHom.comp (NonUnitalStarAlgHom.inr R _ _)

@[simp] theorem inr_apply [Fintype m] [Fintype n] [Monoid R]
    [NonUnitalNonAssocSemiring A] [DistribMulAction R A] [StarAddMonoid A]
    (N : CStarMatrix n n A) :
    inr (m := m) (R := R) N = fromBlocks 0 0 0 N := (rfl)

theorem inl_injective [Fintype m] [Fintype n] [Monoid R]
    [NonUnitalNonAssocSemiring A] [DistribMulAction R A] [StarAddMonoid A] :
    Function.Injective (inl (m := m) (n := n) (R := R) (A := A)) := fun _ _ h ↦
  (fromBlocks_inj.mp h).1

theorem inr_injective [Fintype m] [Fintype n] [Monoid R]
    [NonUnitalNonAssocSemiring A] [DistribMulAction R A] [StarAddMonoid A] :
    Function.Injective (inr (m := m) (n := n) (R := R) (A := A)) := fun _ _ h ↦
  (fromBlocks_inj.mp h).2.2.2

theorem inl_add_inr [Fintype m] [Fintype n] [Monoid R]
    [NonUnitalNonAssocSemiring A] [DistribMulAction R A] [StarAddMonoid A]
    (M : CStarMatrix m m A) (N : CStarMatrix n n A) :
    inl (n := n) (R := R) M + inr (m := m) (R := R) N = fromBlocks M 0 0 N := by
  simp [fromBlocks_add]

theorem inl_mul_inr [Fintype m] [Fintype n] [Monoid R]
    [NonUnitalNonAssocSemiring A] [DistribMulAction R A] [StarAddMonoid A]
    (M : CStarMatrix m m A) (N : CStarMatrix n n A) :
    inl (n := n) (R := R) M * inr (m := m) (R := R) N = 0 := by simp [fromBlocks_multiply]

theorem inr_mul_inl [Fintype m] [Fintype n] [Monoid R]
    [NonUnitalNonAssocSemiring A] [DistribMulAction R A] [StarAddMonoid A]
    (N : CStarMatrix n n A) (M : CStarMatrix m m A) :
    inr (m := m) (R := R) N * inl (n := n) (R := R) M = 0 := by simp [fromBlocks_multiply]

section Norm

variable [Fintype l] [Fintype m] [Fintype n] [Fintype o]
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The operator norm of a block-diagonal `CStarMatrix` (even with rectangular blocks) is the
maximum of the operator norms of its diagonal blocks. -/
@[simp] theorem norm_fromBlocks_zero₁₂_zero₂₁ (M : CStarMatrix n l A) (N : CStarMatrix o m A) :
    ‖fromBlocks M 0 0 N‖ = max ‖M‖ ‖N‖ := by
  have hsq (P : CStarMatrix l l A) (Q : CStarMatrix m m A) :
      ‖fromBlocks P 0 0 Q‖ = max ‖P‖ ‖Q‖ := by
    simpa [Prod.norm_def] using
      NonUnitalStarAlgHom.norm_map (blockDiagNonUnitalStarAlgHom (R := ℂ) (A := A))
        blockDiagNonUnitalStarAlgHom_injective (P, Q)
  rw [← sq_eq_sq₀ (norm_nonneg _) (le_max_iff.mpr (.inl (norm_nonneg M))),
    ← norm_conjTranspose_mul_self]
  simp only [fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
    CStarMatrix.mul_zero, CStarMatrix.zero_mul, add_zero, zero_add]
  rw [hsq, norm_conjTranspose_mul_self, norm_conjTranspose_mul_self,
    max_pow_of_nonneg (norm_nonneg M) (norm_nonneg N) 2]

/-- The operator norm of an anti-diagonal `2 × 2` block `CStarMatrix` is the maximum of the
operator norms of its off-diagonal blocks. -/
@[simp] theorem norm_fromBlocks_zero₁₁_zero₂₂ (M : CStarMatrix n m A) (N : CStarMatrix o l A) :
    ‖fromBlocks 0 M N 0‖ = max ‖M‖ ‖N‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (le_max_iff.mpr (.inl (norm_nonneg M))),
    ← norm_conjTranspose_mul_self]
  simp only [fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
    CStarMatrix.mul_zero, CStarMatrix.zero_mul, add_zero, zero_add]
  rw [norm_fromBlocks_zero₁₂_zero₂₁, norm_conjTranspose_mul_self, norm_conjTranspose_mul_self,
    max_comm, max_pow_of_nonneg (norm_nonneg M) (norm_nonneg N) 2]

/-- The upper-left corner embedding `inl` preserves operator norms. -/
theorem norm_inl [Monoid R] [DistribMulAction R A] (M : CStarMatrix m m A) :
    ‖inl (n := n) (R := R) M‖ = ‖M‖ := by simp

/-- The lower-right corner embedding `inr` preserves operator norms. -/
theorem norm_inr [Monoid R] [DistribMulAction R A] (N : CStarMatrix n n A) :
    ‖inr (m := m) (R := R) N‖ = ‖N‖ := by simp

/-- The upper-left corner embedding `inl` is an isometry. -/
theorem isometry_inl [Monoid R] [DistribMulAction R A] :
    Isometry (inl (m := m) (n := n) (R := R) (A := A)) :=
  AddMonoidHomClass.isometry_of_norm _ norm_inl

/-- The lower-right corner embedding `inr` is an isometry. -/
theorem isometry_inr [Monoid R] [DistribMulAction R A] :
    Isometry (inr (m := m) (n := n) (R := R) (A := A)) :=
  AddMonoidHomClass.isometry_of_norm _ norm_inr

end Norm

end CornerAndBlockNorm

end CStarMatrix
