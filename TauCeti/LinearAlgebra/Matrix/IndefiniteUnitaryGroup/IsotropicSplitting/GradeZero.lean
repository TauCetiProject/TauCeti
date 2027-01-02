/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting
public import TauCeti.LinearAlgebra.Matrix.PairsOppositeWeights
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Congruence
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# The splitting of grade zero

Let `A` be a hermitian matrix on `n` over a commutative ring that pairs only opposite integer
weights `w : n → ℤ` (`Matrix.PairsOppositeWeights`). A **part of grade zero**
(`TauCeti.GradeZeroPart`) is an `n × n₀` matrix `ι` that vanishes in the rows of nonzero weight
and pulls `A` back to a Gram matrix `A₀` on `n₀`, where `n₀` is in bijection with the indices of
weight zero. For invertible `A₀` the columns of `ι` are independent, so `ι` embeds `A₀` onto the
span of the basis vectors of weight zero. If `A` and `A₀` are invertible, the basis vectors of
positive weight span an isotropic frame `k`, and with the dual frame `l = A⁻¹ k` and `ι` they form
an isotropic splitting of `A` over `A₀` (`TauCeti.GradeZeroPart.splitting`).

## Main definitions

* `TauCeti.GradeZeroPart`: a part of grade zero.
* `TauCeti.GradeZeroPart.splitting`: the splitting of grade zero, along the indices of positive
  weight.
* `TauCeti.GradeZeroPart.kronecker`: the Kronecker product of two parts of grade zero, a part of
  grade zero of `A ⊗ₖ B` for the summed weights `(a, b) ↦ w a + v b`, when the weight-zero indices
  of the product are exactly the pairs of weight-zero indices.

## Provenance

Adapted from `New.Seesaw.GradeZeroPart`, `New.Seesaw.GradeZeroPart.splitting` and (for
`kronecker`, the matrix core of the inclusion `Z.incl ⊗ₖ inclMatrix …` of
`New.Seesaw.GradeZeroPart.hom`) in
`src/New/UpperBound/Seesaw/EdgePairEvaluation.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean). The source
states them for the rational Gram matrix of a hermitian space over a CM field; here `A` is any
hermitian matrix over a commutative ring.
-/

public section
noncomputable section

open Matrix
open scoped Kronecker

variable {R : Type*} [CommRing R] {n n₀ : Type*}

namespace TauCeti

variable [StarRing R] [Fintype n]

/-- A **part of grade zero** of a Gram matrix `A` on `n` that pairs only opposite weights `w`: an
`n × n₀` matrix `ι` that vanishes in the rows of nonzero weight and pulls `A` back to the Gram
matrix `A₀` on `n₀`, where `n₀` is in bijection with the indices of weight zero. For invertible
`A₀`, `ι` embeds `A₀` onto the span of the basis vectors of weight zero. -/
structure GradeZeroPart (A : Matrix n n R) (A₀ : Matrix n₀ n₀ R) (w : n → ℤ) where
  /-- The matrix `ι`, with columns indexed by `n₀`. -/
  ι : Matrix n n₀ R
  /-- `n₀` is in bijection with the indices of weight zero. -/
  nonempty_equiv : Nonempty (n₀ ≃ {i : n // w i = 0})
  /-- `ι` vanishes in the rows of nonzero weight. -/
  ι_apply_eq_zero (a : n) (b : n₀) : w a ≠ 0 → ι a b = 0
  /-- `ι` pulls `A` back to `A₀`. -/
  gram_ιι : ιᴴ * A * ι = A₀
  /-- `A` pairs only opposite weights. -/
  pairsOppositeWeights : A.PairsOppositeWeights w

namespace GradeZeroPart

variable {A : Matrix n n R} {A₀ : Matrix n₀ n₀ R} {w : n → ℤ}

/-- Two parts of grade zero with the same matrix `ι` are equal. -/
@[ext]
theorem ext {Z Z' : GradeZeroPart A A₀ w} (h : Z.ι = Z'.ι) : Z = Z' := by
  cases Z
  cases Z'
  cases h
  rfl

section Kronecker

variable {m m₀ : Type*} [Fintype m] {B : Matrix m m R} {B₀ : Matrix m₀ m₀ R} {v : m → ℤ}

/-- The **Kronecker product of two parts of grade zero**: for `Z` over `A` and `Z'` over `B`,
when the weight-zero indices of `A ⊗ₖ B` are exactly the pairs of weight-zero indices of `A` and
`B` (`hzero`), the matrix `Z.ι ⊗ₖ Z'.ι` is a part of grade zero of `A ⊗ₖ B` for the summed weights
`(a, b) ↦ w a + v b`, with weight-zero part `A₀ ⊗ₖ B₀`. -/
def kronecker (Z : GradeZeroPart A A₀ w) (Z' : GradeZeroPart B B₀ v)
    (hzero : ∀ (a : n) (b : m), w a + v b = 0 ↔ w a = 0 ∧ v b = 0) :
    GradeZeroPart (A ⊗ₖ B) (A₀ ⊗ₖ B₀) (fun r : n × m ↦ w r.1 + v r.2) where
  ι := Z.ι ⊗ₖ Z'.ι
  nonempty_equiv := ⟨(Z.nonempty_equiv.some.prodCongr Z'.nonempty_equiv.some).trans
    (Equiv.subtypeProdEquivProd.symm.trans
      (Equiv.subtypeEquivRight fun c ↦ (hzero c.1 c.2).symm))⟩
  ι_apply_eq_zero := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ hne
    change w a₁ + v a₂ ≠ 0 at hne
    rw [kronecker_apply]
    by_cases h : w a₁ = 0
    · rw [Z'.ι_apply_eq_zero a₂ b₂ (by omega), mul_zero]
    · rw [Z.ι_apply_eq_zero a₁ b₁ h, zero_mul]
  gram_ιι := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, Z.gram_ιι, Z'.gram_ιι]
  pairsOppositeWeights := Z.pairsOppositeWeights.kronecker Z'.pairsOppositeWeights

/-- The matrix of a Kronecker product of parts of grade zero is the Kronecker product of the
matrices. -/
@[simp]
theorem kronecker_ι (Z : GradeZeroPart A A₀ w) (Z' : GradeZeroPart B B₀ v)
    (hzero : ∀ (a : n) (b : m), w a + v b = 0 ↔ w a = 0 ∧ v b = 0) :
    (Z.kronecker Z' hzero).ι = Z.ι ⊗ₖ Z'.ι :=
  (rfl)

end Kronecker

variable [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Nontrivial R]

/-- The **splitting of grade zero**: for hermitian invertible `A` and invertible `A₀`, the basis
vectors of positive weight form an isotropic frame `k`, `l = A⁻¹ k` is a dual isotropic frame,
and `ι` embeds `A₀` orthogonally to both. -/
def splitting (Z : GradeZeroPart A A₀ w) (hA : A.IsHermitian) (huA : IsUnit A)
    (huA₀ : IsUnit A₀) : IsotropicSplitting A A₀ {i : n // 0 < w i} where
  k := (1 : Matrix n n R).submatrix id Subtype.val
  l := A⁻¹ * (1 : Matrix n n R).submatrix id Subtype.val
  ι := Z.ι
  isHermitian := hA
  isUnit_core := huA₀
  gram_kk := by
    rw [conjTranspose_submatrix, conjTranspose_one, submatrix_one_mul_mul_submatrix_one]
    ext a b
    rw [submatrix_apply, Matrix.zero_apply]
    exact Z.pairsOppositeWeights.apply_eq_zero (by have := a.property; have := b.property; omega)
  gram_ll := by
    rw [hA.conjTranspose_inv_mul_mul_mul huA, ← Matrix.mul_assoc, conjTranspose_submatrix,
      conjTranspose_one, submatrix_one_mul_mul_submatrix_one]
    ext a b
    rw [submatrix_apply, Matrix.zero_apply]
    exact Z.pairsOppositeWeights.inv.apply_eq_zero
      (by have := a.property; have := b.property; omega)
  gram_lk := by
    rw [hA.conjTranspose_inv_mul_mul_mul huA, conjTranspose_submatrix, conjTranspose_one]
    exact submatrix_one_mul_submatrix_one (Function.Embedding.subtype _)
  gram_ιι := Z.gram_ιι
  gram_ιk := by
    ext a b
    simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : w j = 0
    · rw [Z.pairsOppositeWeights.apply_eq_zero (by have := b.property; omega), mul_zero]
    · rw [Z.ι_apply_eq_zero j a hj, star_zero, zero_mul]
  gram_ιl := by
    rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det A).1 huA)]
    ext a b
    simp [Matrix.mul_apply, Matrix.one_apply, Z.ι_apply_eq_zero b.val a b.property.ne']
  card_eq := by
    -- Count the indices by the sign of their weight.
    have h_zero : Fintype.card {i : n // w i = 0} = Fintype.card n₀ :=
      (Fintype.card_congr Z.nonempty_equiv.some).symm
    have h_pos_neg : Fintype.card {i : n // 0 < w i} = Fintype.card {i : n // w i < 0} := by
      simpa using Z.pairsOppositeWeights.card_subtype_eq huA (0 < ·)
    have h_total : Fintype.card n = Fintype.card {i : n // w i = 0} +
        (Fintype.card {i : n // w i < 0} + Fintype.card {i : n // 0 < w i}) := by
      rw [← Fintype.card_subtype_or_disjoint _ _
          (Pi.disjoint_iff.2 fun i ↦ Prop.disjoint_iff.2 (by omega)),
        ← Fintype.card_subtype_or_disjoint _ _
          (Pi.disjoint_iff.2 fun i ↦ Prop.disjoint_iff.2 (by omega))]
      exact (Fintype.card_congr (Equiv.subtypeUnivEquiv fun i ↦ by omega)).symm
    omega

variable (Z : GradeZeroPart A A₀ w) (hA : A.IsHermitian) (huA : IsUnit A) (huA₀ : IsUnit A₀)

/-- The isotropic frame of the splitting of grade zero is the frame of the basis vectors of
positive weight. -/
@[simp]
theorem splitting_k : (Z.splitting hA huA huA₀).k = (1 : Matrix n n R).submatrix id Subtype.val :=
  (rfl)

/-- The dual frame of the splitting of grade zero is `A⁻¹ k`. -/
@[simp]
theorem splitting_l :
    (Z.splitting hA huA huA₀).l = A⁻¹ * (1 : Matrix n n R).submatrix id Subtype.val :=
  (rfl)

/-- The core of the splitting of grade zero is `ι`. -/
@[simp]
theorem splitting_ι : (Z.splitting hA huA huA₀).ι = Z.ι :=
  (rfl)

end GradeZeroPart

end TauCeti
