/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Module
public import Mathlib.Basic.Real.Star
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries

/-!
# Skew-Hermitian matrices: real coordinates and solutions of `σ P = c X`

The skew-Hermitian complex matrices `X`, with `Xᴴ = -X`, form a real vector space of the same
dimension as the real matrices. The real linear equivalence `Matrix.skewAdjointCoords` sends `X` to
the real matrix with entries `re (X a b) + im (X a b)`. Since `X b a = -conj (X a b)`, the entries
`(a, b)` and `(b, a)` of this real matrix determine `X a b`, and the inverse sends a real matrix
`y` to the matrix with entries `((1 + i) * y a b - (1 - i) * y b a) / 2`.

Over any commutative ring with involution, if `Xᴴ P` is skew-Hermitian and `X α P = δ X`, there
is a skew-Hermitian solution `σ` of `σ P = (δ * star δ) • X`, with entries in every `star`-closed
subring containing those of the data. The proof takes `σ = star δ • X α - δ • (X α)ᴴ - αᴴ Pᴴ X α`.

Reindexing the rows and columns along an equivalence `e : n ≃ m` of index types is a linear
equivalence between the skew-Hermitian matrices indexed by `n` and by `m`
(`Matrix.reindexSkewAdjoint`).

## Main definitions and results

* `Matrix.skewAdjointCoords`: the real linear equivalence of the skew-Hermitian complex matrices
  with the real matrices.
* `Matrix.skewAdjointCoords_apply`, `Matrix.coe_skewAdjointCoords_symm_apply`: its entries and
  those of its inverse.
* `Matrix.reindexSkewAdjoint`: reindexing skew-Hermitian matrices along an equivalence, with
  `Matrix.reindexSkewAdjoint_refl` and `Matrix.reindexSkewAdjoint_trans`.
* `Matrix.exists_conjTranspose_eq_neg_and_mul_eq_smul`: the skew-Hermitian solution of
  `σ P = (δ * star δ) • X`.
* `Matrix.conjTranspose_eq_neg_iff_exists_eq_smul_one`: over a field with involution, a square
  matrix on one index is skew-hermitian exactly when it is `j⁻¹ β` for a self-adjoint `β`, for a
  fixed nonzero skew `j`.

## Provenance

Adapted from `New.skewCoords` and `New.skewOfReal` in
`src/Lib/General/LinearAlgebra/HermitianMatrices.lean` of leanprover-community/riemann-hypothesis
at `bc0e48a9c6` (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended
from https://github.com/lsernau/grh-lean), without their normalising factor `√2` off the
diagonal, and as a single linear equivalence on `skewAdjoint.submodule ℝ (Matrix n n ℂ)`.

`Matrix.exists_conjTranspose_eq_neg_and_mul_eq_smul` is adapted from `New.Filling.skewSolution`,
`New.Filling.conjTranspose_skewSolution`, `New.Filling.skewSolution_mul` and
`New.Filling.isIntMatrix_skewSolution` in `src/New/Spanning/RemainingTerms/FrameCount.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, Copyright 2026 Anthropic,
PBC, descended from https://github.com/lsernau/grh-lean), stated with a subring
in place of the finite adeles.
-/

public section

open Complex

namespace Matrix

variable {n : Type*}

/-- Real coordinates on the skew-Hermitian matrices: the entry `(a, b)` of the coordinate matrix of
`X` is `re (X a b) + im (X a b)`. Since `X b a = -conj (X a b)`, the entries `(a, b)` and `(b, a)`
of the coordinate matrix determine `X a b`. -/
noncomputable def skewAdjointCoords :
    skewAdjoint.submodule ℝ (Matrix n n ℂ) ≃ₗ[ℝ] Matrix n n ℝ where
  toFun X := of fun a b ↦ ((X : Matrix n n ℂ) a b).re + ((X : Matrix n n ℂ) a b).im
  map_add' X Y := by ext; simp; ring
  map_smul' c X := by ext; simp; ring
  invFun y := ⟨of fun a b ↦ ((1 + I) * y a b - (1 - I) * y b a) / 2,
    skewAdjoint.mem_iff.2 <| by
      ext a b
      simp [star_apply]
      ring⟩
  left_inv X := by
    have hX0 : star (X : Matrix n n ℂ) = -X := skewAdjoint.mem_iff.1 X.property
    have hX (a b : n) : (X : Matrix n n ℂ) b a = -star ((X : Matrix n n ℂ) a b) := by
      have h := congrFun₂ hX0 b a
      rw [star_apply, Matrix.neg_apply] at h
      linear_combination h
    ext a b
    simp only [of_apply, ofReal_add, hX a b]
    apply Complex.ext
    · simp
    · simp
      ring
  right_inv y := by
    ext a b
    simp
    ring

@[simp]
theorem skewAdjointCoords_apply (X : skewAdjoint.submodule ℝ (Matrix n n ℂ)) (a b : n) :
    skewAdjointCoords X a b = ((X : Matrix n n ℂ) a b).re + ((X : Matrix n n ℂ) a b).im := by
  simp [skewAdjointCoords]

@[simp]
theorem coe_skewAdjointCoords_symm_apply (y : Matrix n n ℝ) (a b : n) :
    (skewAdjointCoords.symm y : Matrix n n ℂ) a b = ((1 + I) * y a b - (1 - I) * y b a) / 2 := by
  simp [skewAdjointCoords]

section Reindex

variable (R : Type*) {α m : Type*} [Semiring R] [StarMul R] [TrivialStar R] [AddCommGroup α]
  [StarAddMonoid α] [Module R α] [StarModule R α]

/-- **Reindexing skew-Hermitian matrices**: `S ↦ (S_{e⁻¹ i, e⁻¹ j})` along `e : n ≃ m`, as a linear
equivalence of the skew-adjoint matrices. -/
def reindexSkewAdjoint (e : n ≃ m) :
    skewAdjoint.submodule R (Matrix n n α) ≃ₗ[R] skewAdjoint.submodule R (Matrix m m α) where
  toFun S := ⟨(S : Matrix n n α).submatrix e.symm e.symm, skewAdjoint.mem_iff.2 <| by
    rw [star_eq_conjTranspose, conjTranspose_submatrix, ← star_eq_conjTranspose,
      skewAdjoint.mem_iff.1 S.property, submatrix_neg, Pi.neg_apply, Pi.neg_apply]⟩
  invFun S := ⟨(S : Matrix m m α).submatrix e e, skewAdjoint.mem_iff.2 <| by
    rw [star_eq_conjTranspose, conjTranspose_submatrix, ← star_eq_conjTranspose,
      skewAdjoint.mem_iff.1 S.property, submatrix_neg, Pi.neg_apply, Pi.neg_apply]⟩
  map_add' _ _ := Subtype.ext (by simp [submatrix_add])
  map_smul' _ _ := Subtype.ext (by simp [submatrix_smul])
  left_inv S := Subtype.ext (by simp)
  right_inv S := Subtype.ext (by simp)

/-- The matrix of `Matrix.reindexSkewAdjoint R e S` is that of `S`, reindexed. -/
@[simp]
theorem coe_reindexSkewAdjoint_apply (e : n ≃ m) (S : skewAdjoint.submodule R (Matrix n n α)) :
    (reindexSkewAdjoint R e S : Matrix m m α) = (S : Matrix n n α).submatrix e.symm e.symm :=
  (rfl)

/-- The inverse of reindexing along `e` is reindexing along `e.symm`. -/
@[simp]
theorem symm_reindexSkewAdjoint (e : n ≃ m) :
    (reindexSkewAdjoint R (α := α) e).symm = reindexSkewAdjoint R e.symm :=
  (rfl)

/-- Reindexing along the identity equivalence is the identity. -/
@[simp]
theorem reindexSkewAdjoint_refl :
    reindexSkewAdjoint R (α := α) (Equiv.refl n) = LinearEquiv.refl R _ :=
  (rfl)

/-- Reindexing along `e` and then along `e'` is reindexing along `e.trans e'`. -/
@[simp]
theorem reindexSkewAdjoint_trans {p : Type*} (e : n ≃ m) (e' : m ≃ p) :
    (reindexSkewAdjoint R (α := α) e).trans (reindexSkewAdjoint R e') =
      reindexSkewAdjoint R (e.trans e') :=
  (rfl)

end Reindex

section SkewSolution

variable {R ι : Type*} [CommRing R] [StarRing R] [Fintype ι] [Fintype n]

/-- **A skew-hermitian solution of `σ P = δ star(δ) X`.** If `Xᴴ P` is skew-hermitian and
`X α P = δ X`, then some skew-hermitian `σ` has `σ P = δ star(δ) X`, with entries in every
subring closed under `star` that contains the entries of `P`, `X`, `α` and `δ`. The witness is
`σ = star δ • X α - δ • (X α)ᴴ - αᴴ Pᴴ X α`. -/
theorem exists_conjTranspose_eq_neg_and_mul_eq_smul (O : Subring R)
    (hO : ∀ x ∈ O, star x ∈ O) {P X : Matrix ι n R} {α : Matrix n ι R} {δ : R}
    (h_gram : Xᴴ * P = -(Pᴴ * X)) (h_solve : X * α * P = δ • X) (hP : ∀ a b, P a b ∈ O)
    (hX : ∀ a b, X a b ∈ O) (hα : ∀ a b, α a b ∈ O) (hδ : δ ∈ O) :
    ∃ σ : Matrix ι ι R, σᴴ = -σ ∧ σ * P = (δ * star δ) • X ∧ ∀ a b, σ a b ∈ O := by
  have hXα : ∀ a b, (X * α) a b ∈ O := Matrix.mul_apply_mem hX hα
  have hPX : ∀ a b, (Pᴴ * X) a b ∈ O := Matrix.mul_apply_mem (fun a b ↦ hO _ (hP b a)) hX
  have hαPX : ∀ a b, (αᴴ * (Pᴴ * X)) a b ∈ O :=
    Matrix.mul_apply_mem (fun a b ↦ hO _ (hα b a)) hPX
  have hσ (a b : ι) : (star δ • (X * α) - δ • (X * α)ᴴ - αᴴ * (Pᴴ * X) * α) a b ∈ O := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply, smul_eq_mul]
    exact O.sub_mem (O.sub_mem (O.mul_mem (hO _ hδ) (hXα a b)) (O.mul_mem hδ (hO _ (hXα b a))))
      (Matrix.mul_apply_mem hαPX hα a b)
  refine ⟨star δ • (X * α) - δ • (X * α)ᴴ - αᴴ * (Pᴴ * X) * α, ?_, ?_, hσ⟩
  · simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_mul,
      conjTranspose_conjTranspose, star_star, h_gram, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Pᴴ]
    abel
  · have h_third : αᴴ * (Pᴴ * X) * α * P = δ • (αᴴ * (Pᴴ * X)) := by
      simp only [← Matrix.mul_smul, ← h_solve, Matrix.mul_assoc]
    have h_second : (X * α)ᴴ * P = -(αᴴ * (Pᴴ * X)) := by
      rw [conjTranspose_mul, Matrix.mul_assoc, h_gram, Matrix.mul_neg]
    simp only [Matrix.sub_mul, Matrix.smul_mul, h_solve, h_second, h_third]
    module

end SkewSolution

section OneIndex

variable {K p : Type*} [Field K] [StarRing K] [Unique p] [DecidableEq p]

/-- On one index, the skew-hermitian matrices are the `j⁻¹ β` with `β` self-adjoint, for a fixed
nonzero skew `j` (`star j = -j`). -/
theorem conjTranspose_eq_neg_iff_exists_eq_smul_one {j : K} (hj : star j = -j) (hj₀ : j ≠ 0)
    {X : Matrix p p K} :
    Xᴴ = -X ↔ ∃ β : K, star β = β ∧ X = (j⁻¹ * β) • 1 := by
  -- On one index, `X` is the scalar matrix of its only entry.
  have hX : X = X default default • (1 : Matrix p p K) := by
    ext a b
    simp [Unique.eq_default a, Unique.eq_default b]
  refine ⟨fun h ↦ ⟨j * X default default, ?_, ?_⟩, ?_⟩
  · have := congrFun₂ h default default
    simp only [conjTranspose_apply] at this
    rw [star_mul, this, Matrix.neg_apply, hj, neg_mul_neg, mul_comm]
  · rwa [inv_mul_cancel_left₀ hj₀]
  · rintro ⟨β, hβ, rfl⟩
    ext a b
    simp [Unique.eq_default a, Unique.eq_default b, hj, hβ, mul_comm]

end OneIndex

end Matrix
