/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The splitting of grade zero

Let `A` be a hermitian Gram matrix on `n`, graded by integer weights `w : n → ℤ` so that `A` pairs
two basis vectors only if their weights add up to zero. A **part of grade zero**
(`TauCeti.GradeZeroPart`) is an `n × n₀` matrix `ι` that vanishes in the rows of nonzero weight and
pulls `A` back to a Gram matrix `A₀` on `n₀`, with a bijection of `n₀` onto the indices of weight
zero. For invertible `A₀` the columns of `ι` are independent, so `ι` embeds `A₀` onto the span of
the basis vectors of weight zero. If `A` and `A₀` are invertible, the basis vectors of positive
weight span an isotropic frame `k`, and with the dual frame `l = A⁻¹ k` and `ι` they form an
isotropic splitting of `A` over `A₀` (`TauCeti.GradeZeroPart.splitting`).

## Main definitions

* `TauCeti.GradeZeroPart`: a part of grade zero.
* `TauCeti.GradeZeroPart.splitting`: the splitting of grade zero, along the indices of positive
  weight.

## Main results

* `TauCeti.GradeZeroPart.inv_apply_eq_zero`: `A⁻¹` also pairs only opposite weights.
* `TauCeti.GradeZeroPart.card_subtype_eq`: each set of weights occurs as often as its negative.

## Provenance

Adapted from `New.Seesaw.GradeZeroPart`, `New.Seesaw.GradeZeroPart.diagonal_eq_conj`,
`New.Seesaw.GradeZeroPart.inv_J_apply_eq_zero_of_add_ne_zero`,
`New.Seesaw.GradeZeroPart.card_weight_eq_card_neg_weight` and
`New.Seesaw.GradeZeroPart.splitting` in `src/New/UpperBound/Seesaw/EdgePairEvaluation.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean). The source
states them for the rational Gram matrix of a hermitian space over a CM field and counts weights
through traces, in characteristic zero; here `A` is any matrix over a field with involution, and
the count uses the rank of a block of `A`.
-/

public section

noncomputable section

open Matrix

namespace TauCeti

variable {K : Type*} [Field K] [StarRing K] {n n₀ : Type*} [Fintype n]

/-- A **part of grade zero** of a Gram matrix `A` on `n` graded by integer weights `w`, where `A`
pairs two basis vectors only if their weights add up to zero: an `n × n₀` matrix `ι` that
vanishes in the rows of nonzero weight and pulls `A` back to the Gram matrix `A₀` on `n₀`,
together with a bijection of `n₀` onto the indices of weight zero. For invertible `A₀`, `ι` embeds
`A₀` onto the span of the basis vectors of weight zero. -/
structure GradeZeroPart (A : Matrix n n K) (A₀ : Matrix n₀ n₀ K) (w : n → ℤ) where
  /-- An injection that labels the indices of weight zero by `n₀`. -/
  index : n₀ ↪ n
  /-- The image of `index` is the set of indices of weight zero. -/
  mem_range_index (i : n) : i ∈ Set.range index ↔ w i = 0
  /-- The matrix `ι`, with columns indexed by `n₀`. -/
  ι : Matrix n n₀ K
  /-- `ι` vanishes in the rows of nonzero weight. -/
  ι_eq_zero (a : n) (b : n₀) : w a ≠ 0 → ι a b = 0
  /-- `ι` pulls `A` back to `A₀`. -/
  gram_ι : ιᴴ * A * ι = A₀
  /-- `A` pairs two basis vectors only if their weights add up to zero. -/
  add_eq_zero_of_ne_zero (a b : n) : A a b ≠ 0 → w a + w b = 0

namespace GradeZeroPart

variable {A : Matrix n n K} {A₀ : Matrix n₀ n₀ K} {w : n → ℤ}

/-- `A` vanishes at two indices whose weights do not add up to zero. -/
theorem apply_eq_zero (Z : GradeZeroPart A A₀ w) {a b : n} (hab : w a + w b ≠ 0) : A a b = 0 :=
  by_contra fun h ↦ hab (Z.add_eq_zero_of_ne_zero a b h)

variable [DecidableEq n]

/-- Conjugation by an invertible `A` exchanges a diagonal function of the weights with its
reflection across zero: `diag(f ∘ w) = A diag(f ∘ (-w)) A⁻¹`. -/
theorem diagonal_eq_mul_mul_inv (Z : GradeZeroPart A A₀ w) (hA : IsUnit A) (f : ℤ → K) :
    diagonal (fun i ↦ f (w i)) = A * diagonal (fun i ↦ f (-w i)) * A⁻¹ := by
  have h : diagonal (fun i ↦ f (w i)) * A = A * diagonal (fun i ↦ f (-w i)) := by
    ext a b
    by_cases hab : w a + w b = 0
    · simp [show w a = -w b by omega, mul_comm]
    · simp [Z.apply_eq_zero hab]
  rw [← h, Matrix.mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).1 hA), Matrix.mul_one]

/-- The inverse of an invertible `A` also pairs only opposite weights. -/
theorem inv_apply_eq_zero (Z : GradeZeroPart A A₀ w) (hA : IsUnit A) {a b : n}
    (hab : w a + w b ≠ 0) : A⁻¹ a b = 0 := by
  -- Multiply the conjugation identity for the indicator of `w b` by `A⁻¹` on the left.
  have h := congrArg (A⁻¹ * ·) (Z.diagonal_eq_mul_mul_inv hA fun t ↦ if t = w b then 1 else 0)
  simp only [← Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det A).1 hA),
    Matrix.one_mul] at h
  simpa [show -w a ≠ w b by omega] using congr_fun₂ h a b

/-- For an invertible `A`, the indices of weight in `-S` are at most as many as those of weight in
`S`: `A` maps the coordinates of weight in `S` onto those of weight in `-S`, so the block of `A`
with rows of weight in `-S` and columns of weight in `S` has a right inverse, the corresponding
block of `A⁻¹`. -/
theorem card_subtype_neg_le (Z : GradeZeroPart A A₀ w) (hA : IsUnit A) (P : ℤ → Prop)
    [DecidablePred P] :
    Fintype.card {i : n // P (-w i)} ≤ Fintype.card {i : n // P (w i)} := by
  set Q := {i : n // P (-w i)}
  set S := {i : n // P (w i)}
  have h_one : A.submatrix (Subtype.val : Q → n) (Subtype.val : S → n) *
      A⁻¹.submatrix (Subtype.val : S → n) (Subtype.val : Q → n) = 1 := by
    ext q q'
    have h := congr_fun₂ (mul_nonsing_inv A ((isUnit_iff_isUnit_det A).1 hA)) q.val q'.val
    rw [Matrix.mul_apply, ← Fintype.sum_subtype_add_sum_subtype (fun j ↦ P (w j))] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [submatrix_apply, Subtype.ext_iff, Matrix.one_apply] at h ⊢
    rw [← h, left_eq_add]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Z.apply_eq_zero fun hj ↦ j.property (by have := q.property; rwa [show w j = -w q by omega]),
      zero_mul]
  calc Fintype.card Q = (1 : Matrix Q Q K).rank := (rank_one).symm
    _ ≤ (A.submatrix (Subtype.val : Q → n) (Subtype.val : S → n)).rank := by
      rw [← h_one]
      exact rank_mul_le_left _ _
    _ ≤ Fintype.card S := rank_le_card_width _

/-- For an invertible `A`, each set of weights occurs as often as its negative. -/
theorem card_subtype_eq (Z : GradeZeroPart A A₀ w) (hA : IsUnit A) (P : ℤ → Prop)
    [DecidablePred P] :
    Fintype.card {i : n // P (w i)} = Fintype.card {i : n // P (-w i)} :=
  le_antisymm (by simpa using Z.card_subtype_neg_le hA fun t ↦ P (-t))
    (Z.card_subtype_neg_le hA P)

variable [Fintype n₀] [DecidableEq n₀]

/-- The **splitting of grade zero**: for hermitian invertible `A` and invertible `A₀`, the basis
vectors of positive weight form an isotropic frame `k`, `l = A⁻¹ k` is a dual isotropic frame,
and `ι` embeds `A₀` orthogonally to both. -/
def splitting (Z : GradeZeroPart A A₀ w) (hA : A.IsHermitian) (huA : IsUnit A)
    (huA₀ : IsUnit A₀) : IsotropicSplitting A A₀ {i : n // 0 < w i} where
  k := (1 : Matrix n n K).submatrix id Subtype.val
  l := A⁻¹ * (1 : Matrix n n K).submatrix id Subtype.val
  ι := Z.ι
  isHermitian := hA
  isUnit_core := huA₀
  gram_kk := by
    ext a b
    simp [Matrix.mul_apply, Matrix.one_apply, Z.apply_eq_zero (a := a.val) (b := b.val)
      (by have := a.property; have := b.property; omega)]
  gram_ll := by
    have hdet := (isUnit_iff_isUnit_det A).1 huA
    have hinv : (A⁻¹)ᴴ = A⁻¹ := by rw [conjTranspose_nonsing_inv, hA.eq]
    simp only [conjTranspose_mul, hinv, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hdet]
    ext a b
    simp [Matrix.mul_apply, Matrix.one_apply, Z.inv_apply_eq_zero huA (a := a.val) (b := b.val)
      (by have := a.property; have := b.property; omega)]
  gram_lk := by
    have hdet := (isUnit_iff_isUnit_det A).1 huA
    have hinv : (A⁻¹)ᴴ = A⁻¹ := by rw [conjTranspose_nonsing_inv, hA.eq]
    simp only [conjTranspose_mul, hinv, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hdet]
    ext a b
    simp [Matrix.mul_apply, Matrix.one_apply, Subtype.ext_iff]
  gram_ιι := Z.gram_ι
  gram_ιk := by
    ext a b
    simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : w j = 0
    · rw [Z.apply_eq_zero (by have := b.property; omega), mul_zero]
    · rw [Z.ι_eq_zero j a hj, star_zero, zero_mul]
  gram_ιl := by
    rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det A).1 huA)]
    ext a b
    simp [Matrix.mul_apply, Matrix.one_apply, Z.ι_eq_zero b.val a b.property.ne']
  card_eq := by
    -- Count the indices by the sign of their weight.
    have h_zero : Fintype.card {i : n // w i = 0} = Fintype.card n₀ := by
      rw [← Fintype.card_range Z.index]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ (Z.mem_range_index i).symm)
    have h_pos_neg : Fintype.card {i : n // 0 < w i} = Fintype.card {i : n // w i < 0} := by
      simpa using Z.card_subtype_eq huA (0 < ·)
    have h_total : Fintype.card n = Fintype.card {i : n // w i = 0} +
        (Fintype.card {i : n // w i < 0} + Fintype.card {i : n // 0 < w i}) := by
      rw [← Fintype.card_subtype_or_disjoint _ _
          (Pi.disjoint_iff.2 fun i ↦ Prop.disjoint_iff.2 (by omega)),
        ← Fintype.card_subtype_or_disjoint _ _
          (Pi.disjoint_iff.2 fun i ↦ Prop.disjoint_iff.2 (by omega))]
      exact (Fintype.card_congr (Equiv.subtypeUnivEquiv fun i ↦ by omega)).symm
    omega

end GradeZeroPart

end TauCeti
