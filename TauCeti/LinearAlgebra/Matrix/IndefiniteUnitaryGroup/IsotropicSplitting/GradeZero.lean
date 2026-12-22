/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# The splitting of grade zero

Let `A` be a square matrix on `n` over a commutative ring, and `w : n → ℤ` integer weights. `A`
**pairs only opposite weights** (`Matrix.PairsOppositeWeights`) if `A a b = 0` whenever
`w a + w b ≠ 0`. Then so does `A⁻¹`, and for invertible `A` over a nontrivial ring each set of
weights occurs as often as its negative.

For hermitian `A` pairing only opposite weights, a **part of grade zero**
(`TauCeti.GradeZeroPart`) is an `n × n₀` matrix `ι` that vanishes in the rows of nonzero weight
and pulls `A` back to a Gram matrix `A₀` on `n₀`, where `n₀` is in bijection with the indices of
weight zero. For invertible `A₀` the columns of `ι` are independent, so `ι` embeds `A₀` onto the
span of the basis vectors of weight zero. If `A` and `A₀` are invertible, the basis vectors of
positive weight span an isotropic frame `k`, and with the dual frame `l = A⁻¹ k` and `ι` they form
an isotropic splitting of `A` over `A₀` (`TauCeti.GradeZeroPart.splitting`).

## Main definitions

* `Matrix.PairsOppositeWeights`: `A` pairs only opposite weights.
* `TauCeti.GradeZeroPart`: a part of grade zero.
* `TauCeti.GradeZeroPart.splitting`: the splitting of grade zero, along the indices of positive
  weight.

## Main results

* `Matrix.pairsOppositeWeights_iff`: `A` pairs only opposite weights if and only if its entries
  at two weights that do not add up to zero vanish.
* `Matrix.PairsOppositeWeights.inv`: `A⁻¹` also pairs only opposite weights.
* `Matrix.PairsOppositeWeights.card_subtype_eq`: for invertible `A`, each set of weights occurs as
  often as its negative.

## Provenance

Adapted from `New.Seesaw.GradeZeroPart`, `New.Seesaw.GradeZeroPart.diagonal_eq_conj`,
`New.Seesaw.GradeZeroPart.inv_J_apply_eq_zero_of_add_ne_zero`,
`New.Seesaw.GradeZeroPart.card_weight_eq_card_neg_weight` and
`New.Seesaw.GradeZeroPart.splitting` in `src/New/UpperBound/Seesaw/EdgePairEvaluation.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean). The source
states them for the rational Gram matrix of a hermitian space over a CM field and counts weights
through traces, in characteristic zero; here `A` is any matrix over a commutative ring, the
statements about `A⁻¹` and the weights need only that `A` pairs opposite weights, and the count
uses a left inverse of a block of `A`.
-/

public section
noncomputable section

open Matrix

variable {R : Type*} [CommRing R] {n n₀ : Type*}

namespace Matrix

/-- `A` **pairs only opposite weights** `w`: its entry at `(a, b)` vanishes unless
`w a + w b = 0`. -/
def PairsOppositeWeights (A : Matrix n n R) (w : n → ℤ) : Prop :=
  ∀ a b, A a b ≠ 0 → w a + w b = 0

/-- `A` pairs only opposite weights if and only if its entries at two weights that do not add up
to zero vanish. -/
theorem pairsOppositeWeights_iff {A : Matrix n n R} {w : n → ℤ} :
    A.PairsOppositeWeights w ↔ ∀ a b, w a + w b ≠ 0 → A a b = 0 :=
  ⟨fun hw a b hab ↦ by_contra fun h ↦ hab (hw a b h),
    fun h a b hab ↦ by_contra fun h' ↦ hab (h a b h')⟩

namespace PairsOppositeWeights

variable {A : Matrix n n R} {w : n → ℤ}

/-- A matrix whose entries at two weights that do not add up to zero vanish pairs only opposite
weights. -/
theorem of_apply_eq_zero (h : ∀ a b, w a + w b ≠ 0 → A a b = 0) : A.PairsOppositeWeights w :=
  pairsOppositeWeights_iff.2 h

/-- An entry of `A` at two weights that do not add up to zero vanishes. -/
theorem apply_eq_zero (hw : A.PairsOppositeWeights w) {a b : n} (hab : w a + w b ≠ 0) :
    A a b = 0 :=
  by_contra fun h ↦ hab (hw a b h)

variable [Fintype n] [DecidableEq n]

/-- Conjugation by an invertible `A` exchanges a diagonal function of the weights with its
reflection across zero: `diag(f ∘ w) = A diag(f ∘ (-w)) A⁻¹`. -/
theorem diagonal_eq_mul_mul_inv (hw : A.PairsOppositeWeights w) (hA : IsUnit A) (f : ℤ → R) :
    diagonal (fun i ↦ f (w i)) = A * diagonal (fun i ↦ f (-w i)) * A⁻¹ := by
  have h : diagonal (fun i ↦ f (w i)) * A = A * diagonal (fun i ↦ f (-w i)) := by
    ext a b
    by_cases hab : w a + w b = 0
    · simp [show w a = -w b by omega, mul_comm]
    · simp [hw.apply_eq_zero hab]
  rw [← h, Matrix.mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).1 hA), Matrix.mul_one]

/-- The inverse `A⁻¹` also pairs only opposite weights. -/
theorem inv (hw : A.PairsOppositeWeights w) : A⁻¹.PairsOppositeWeights w := by
  intro a b hab
  by_contra h
  by_cases hA : IsUnit A
  · -- Multiply the conjugation identity for the indicator of `w b` by `A⁻¹` on the left.
    have h' := congrArg (A⁻¹ * ·) (hw.diagonal_eq_mul_mul_inv hA fun t ↦ if t = w b then 1 else 0)
    simp only [← Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det A).1 hA),
      Matrix.one_mul] at h'
    exact hab (by simpa [show -w a ≠ w b by omega] using congr_fun₂ h' a b)
  · rw [nonsing_inv_apply_not_isUnit A ((isUnit_iff_isUnit_det A).not.1 hA)] at hab
    exact hab rfl

/-- For an invertible `A` over a nontrivial ring, the indices of weight in `-S` are at most as
many as those of weight in `S`: the block of `A` with rows of weight in `-S` and columns of weight
in `S` has a right inverse, the corresponding block of `A⁻¹`. -/
theorem card_subtype_neg_le [Nontrivial R] (hw : A.PairsOppositeWeights w) (hA : IsUnit A)
    (P : ℤ → Prop) [DecidablePred P] :
    Fintype.card {i : n // P (-w i)} ≤ Fintype.card {i : n // P (w i)} := by
  set Q := {i : n // P (-w i)}
  set S := {i : n // P (w i)}
  refine card_le_card_of_mul_eq_one (B := A.submatrix (Subtype.val : Q → n) (Subtype.val : S → n))
    (A := A⁻¹.submatrix (Subtype.val : S → n) (Subtype.val : Q → n)) ?_
  ext q q'
  have h := congr_fun₂ (mul_nonsing_inv A ((isUnit_iff_isUnit_det A).1 hA)) q.val q'.val
  rw [Matrix.mul_apply, ← Fintype.sum_subtype_add_sum_subtype (fun j ↦ P (w j))] at h
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [submatrix_apply, Subtype.ext_iff, Matrix.one_apply] at h ⊢
  rw [← h, left_eq_add]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [hw.apply_eq_zero fun hj ↦ j.property (by have := q.property; rwa [show w j = -w q by omega]),
    zero_mul]

/-- For an invertible `A` over a nontrivial ring, each set of weights occurs as often as its
negative. -/
theorem card_subtype_eq [Nontrivial R] (hw : A.PairsOppositeWeights w) (hA : IsUnit A)
    (P : ℤ → Prop) [DecidablePred P] :
    Fintype.card {i : n // P (w i)} = Fintype.card {i : n // P (-w i)} :=
  le_antisymm (by simpa using hw.card_subtype_neg_le hA fun t ↦ P (-t))
    (hw.card_subtype_neg_le hA P)

end PairsOppositeWeights

end Matrix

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
  ι_eq_zero (a : n) (b : n₀) : w a ≠ 0 → ι a b = 0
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

variable [DecidableEq n]

/-- `lᴴ A X = kᴴ X` for the dual frame `l = A⁻¹ k` of a hermitian invertible `A`. -/
private theorem conjTranspose_inv_mul_mul_mul_eq {m : Type*} (hA : A.IsHermitian)
    (huA : IsUnit A) (k : Matrix n m R) {p : Type*} (X : Matrix n p R) :
    (A⁻¹ * k)ᴴ * A * X = kᴴ * X := by
  simp only [conjTranspose_mul, hA.inv.eq, Matrix.mul_assoc,
    nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det A).1 huA)]

variable [Fintype n₀] [DecidableEq n₀] [Nontrivial R]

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
    ext a b
    simp [Matrix.mul_apply, Matrix.one_apply,
      Z.pairsOppositeWeights.apply_eq_zero (a := a.val) (b := b.val)
        (by have := a.property; have := b.property; omega)]
  gram_ll := by
    rw [conjTranspose_inv_mul_mul_mul_eq hA huA]
    ext a b
    simp [Matrix.mul_apply, Matrix.one_apply,
      Z.pairsOppositeWeights.inv.apply_eq_zero (a := a.val) (b := b.val)
        (by have := a.property; have := b.property; omega)]
  gram_lk := by
    rw [conjTranspose_inv_mul_mul_mul_eq hA huA]
    ext a b
    simp [Matrix.mul_apply, Matrix.one_apply, Subtype.ext_iff]
  gram_ιι := Z.gram_ιι
  gram_ιk := by
    ext a b
    simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : w j = 0
    · rw [Z.pairsOppositeWeights.apply_eq_zero (by have := b.property; omega), mul_zero]
    · rw [Z.ι_eq_zero j a hj, star_zero, zero_mul]
  gram_ιl := by
    rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det A).1 huA)]
    ext a b
    simp [Matrix.mul_apply, Matrix.one_apply, Z.ι_eq_zero b.val a b.property.ne']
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
