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

/-!
# Real coordinates on skew-Hermitian matrices

The skew-Hermitian complex matrices `X`, with `Xᴴ = -X`, form a real vector space of the same
dimension as the real matrices. The real linear equivalence `Matrix.skewAdjointCoords` sends `X` to
the real matrix with entries `re (X a b) + im (X a b)`. Since `X b a = -conj (X a b)`, the entries
`(a, b)` and `(b, a)` of this real matrix determine `X a b`, and the inverse sends a real matrix
`y` to the matrix with entries `((1 + i) * y a b - (1 - i) * y b a) / 2`.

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

## Provenance

Adapted from `New.skewCoords` and `New.skewOfReal` in
`src/Lib/General/LinearAlgebra/HermitianMatrices.lean` of leanprover-community/riemann-hypothesis
at `bc0e48a9c6` (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended
from https://github.com/lsernau/grh-lean), without their normalising factor `√2` off the
diagonal, and as a single linear equivalence on `skewAdjoint.submodule ℝ (Matrix n n ℂ)`.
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

end Matrix
