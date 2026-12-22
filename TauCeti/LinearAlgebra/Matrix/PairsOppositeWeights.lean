/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Matrices pairing only opposite weights

Let `A` be a square matrix on `n` over a commutative ring and `w : n → ℤ` integer weights. `A`
**pairs only opposite weights** (`Matrix.PairsOppositeWeights`) if `A a b = 0` whenever
`w a + w b ≠ 0`, as the Gram matrix of a graded hermitian space does. Then a diagonal function of
the weights commutes with `A` up to reflecting the weights, `A⁻¹` pairs only opposite weights too,
and for invertible `A` over a nontrivial ring each set of weights occurs as often as its negative.

## Main definitions

* `Matrix.PairsOppositeWeights`: `A` pairs only opposite weights.

## Main results

* `Matrix.pairsOppositeWeights_iff`, `Matrix.PairsOppositeWeights.of_apply_eq_zero`: the condition
  in terms of vanishing entries.
* `Matrix.PairsOppositeWeights.diagonal_mul_eq_mul_diagonal`: `diag(f ∘ w) A = A diag(f ∘ (-w))`.
* `Matrix.PairsOppositeWeights.inv`: `A⁻¹` also pairs only opposite weights.
* `Matrix.PairsOppositeWeights.card_subtype_eq`: for invertible `A`, each set of weights occurs as
  often as its negative.

## Provenance

Adapted from `New.Seesaw.GradeZeroPart.diagonal_eq_conj`,
`New.Seesaw.GradeZeroPart.inv_J_apply_eq_zero_of_add_ne_zero` and
`New.Seesaw.GradeZeroPart.card_weight_eq_card_neg_weight` in
`src/New/UpperBound/Seesaw/EdgePairEvaluation.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean). The source
states them for the rational Gram matrix of a hermitian space over a CM field and counts weights
through traces, in characteristic zero; here `A` is any matrix over a commutative ring, and the
count uses a right inverse of a block of `A`, a block of `A⁻¹`.
-/

public section

variable {R : Type*} [CommRing R] {n : Type*}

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

/-- **Weights and pairing commute up to a sign**: `diag(f ∘ w) A = A diag(f ∘ (-w))`. -/
theorem diagonal_mul_eq_mul_diagonal (hw : A.PairsOppositeWeights w) (f : ℤ → R) :
    diagonal (fun i ↦ f (w i)) * A = A * diagonal (fun i ↦ f (-w i)) := by
  ext a b
  by_cases hab : w a + w b = 0
  · simp [show w a = -w b by omega, mul_comm]
  · simp [hw.apply_eq_zero hab]

/-- Conjugation by an invertible `A` exchanges a diagonal function of the weights with its
reflection across zero: `diag(f ∘ w) = A diag(f ∘ (-w)) A⁻¹`. -/
theorem diagonal_eq_mul_mul_inv (hw : A.PairsOppositeWeights w) (hA : IsUnit A) (f : ℤ → R) :
    diagonal (fun i ↦ f (w i)) = A * diagonal (fun i ↦ f (-w i)) * A⁻¹ := by
  rw [← hw.diagonal_mul_eq_mul_diagonal, Matrix.mul_assoc,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).1 hA), Matrix.mul_one]

/-- The inverse `A⁻¹` also pairs only opposite weights. -/
theorem inv (hw : A.PairsOppositeWeights w) : A⁻¹.PairsOppositeWeights w := by
  refine of_apply_eq_zero fun a b hab ↦ ?_
  by_cases hA : IsUnit A
  · have hdet := (isUnit_iff_isUnit_det A).1 hA
    -- Conjugate the commutation for the indicator `f` of `w b` by `A⁻¹`.
    set f : ℤ → R := fun t ↦ if t = w b then 1 else 0
    have h : A⁻¹ * diagonal (fun i ↦ f (w i)) = diagonal (fun i ↦ f (-w i)) * A⁻¹ :=
      calc A⁻¹ * diagonal (fun i ↦ f (w i))
          = A⁻¹ * diagonal (fun i ↦ f (w i)) * (A * A⁻¹) := by
            rw [mul_nonsing_inv A hdet, Matrix.mul_one]
        _ = A⁻¹ * (diagonal (fun i ↦ f (w i)) * A) * A⁻¹ := by simp only [Matrix.mul_assoc]
        _ = A⁻¹ * (A * diagonal (fun i ↦ f (-w i))) * A⁻¹ := by
            rw [hw.diagonal_mul_eq_mul_diagonal]
        _ = diagonal (fun i ↦ f (-w i)) * A⁻¹ := by
            rw [← Matrix.mul_assoc A⁻¹, nonsing_inv_mul A hdet, Matrix.one_mul]
    simpa [f, show -w a ≠ w b by omega] using congr_fun₂ h a b
  · rw [nonsing_inv_apply_not_isUnit A ((isUnit_iff_isUnit_det A).not.1 hA), Matrix.zero_apply]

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
