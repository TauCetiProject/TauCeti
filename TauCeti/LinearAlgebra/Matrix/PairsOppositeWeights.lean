/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Matrices pairing only opposite weights

Let `A` be a square matrix on `n` and `w : n → ℤ` integer weights. `A`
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
* `Matrix.PairsOppositeWeights.neg`, `Matrix.PairsOppositeWeights.fromBlocks`: negation and
  block-diagonal sums preserve pairing only opposite weights.
* `Matrix.PairsOppositeWeights.kronecker`: a Kronecker product pairs only opposite weights for the
  summed weights `(a, b) ↦ w a + v b`.

## Provenance

Adapted from `New.Seesaw.GradeZeroPart.diagonal_eq_conj`,
`New.Seesaw.GradeZeroPart.inv_J_apply_eq_zero_of_add_ne_zero` and
`New.Seesaw.GradeZeroPart.card_weight_eq_card_neg_weight` in
`src/New/UpperBound/Seesaw/EdgePairEvaluation.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean). The source
states them for the rational Gram matrix of a hermitian space over a CM field and counts weights
through traces, in characteristic zero. Here `A` is any matrix, over a commutative ring once `A⁻¹`
appears; the inverse is handled by `Matrix.units_inv_apply_eq_zero_of_apply_eq_zero`, and the
count uses a right inverse of a block of `A`, a block of `A⁻¹`.
-/

public section

open scoped Kronecker

variable {R : Type*} {n : Type*}

namespace Matrix

section Zero

variable [Zero R]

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

end Zero

namespace PairsOppositeWeights

section Zero

variable [Zero R] {A : Matrix n n R} {w : n → ℤ}

/-- A matrix whose entries at two weights that do not add up to zero vanish pairs only opposite
weights. -/
theorem of_apply_eq_zero (h : ∀ a b, w a + w b ≠ 0 → A a b = 0) : A.PairsOppositeWeights w :=
  pairsOppositeWeights_iff.2 h

/-- An entry of `A` at two weights that do not add up to zero vanishes. -/
theorem apply_eq_zero (hw : A.PairsOppositeWeights w) {a b : n} (hab : w a + w b ≠ 0) :
    A a b = 0 :=
  by_contra fun h ↦ hab (hw a b h)

/-- The block-diagonal sum `fromBlocks A 0 0 B` of two matrices pairing only opposite weights
`w`, `v` pairs only opposite weights for `Sum.elim w v`. -/
theorem fromBlocks {m : Type*} {A : Matrix n n R} {B : Matrix m m R} {w : n → ℤ} {v : m → ℤ}
    (hA : A.PairsOppositeWeights w) (hB : B.PairsOppositeWeights v) :
    (Matrix.fromBlocks A 0 0 B).PairsOppositeWeights (Sum.elim w v) := by
  refine of_apply_eq_zero ?_
  rintro (a | a) (b | b) hab
  · exact hA.apply_eq_zero hab
  · rfl
  · rfl
  · exact hB.apply_eq_zero hab

end Zero

/-- Negating a matrix preserves pairing only opposite weights. -/
theorem neg [NegZeroClass R] {A : Matrix n n R} {w : n → ℤ}
    (hA : A.PairsOppositeWeights w) : (-A).PairsOppositeWeights w :=
  of_apply_eq_zero fun a b hab ↦ by rw [Matrix.neg_apply, hA.apply_eq_zero hab, neg_zero]

section Kronecker

variable {m : Type*} [MulZeroClass R]

/-- The **Kronecker product** of two matrices pairing only opposite weights `w`, `v` pairs only
opposite weights for the summed weights `(a, b) ↦ w a + v b`. -/
theorem kronecker {A : Matrix n n R} {B : Matrix m m R} {w : n → ℤ} {v : m → ℤ}
    (hA : A.PairsOppositeWeights w) (hB : B.PairsOppositeWeights v) :
    (A ⊗ₖ B).PairsOppositeWeights fun r : n × m ↦ w r.1 + v r.2 := by
  rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ hab
  rw [kronecker_apply] at hab
  have h₁ := hA a₁ b₁ (left_ne_zero_of_mul hab)
  have h₂ := hB a₂ b₂ (right_ne_zero_of_mul hab)
  change w a₁ + v a₂ + (w b₁ + v b₂) = 0
  omega

end Kronecker

variable [Fintype n] [DecidableEq n]

/-- **Weights and pairing commute up to a sign**: `diag(f ∘ w) A = A diag(f ∘ (-w))`. -/
theorem diagonal_mul_eq_mul_diagonal [CommSemiring R] {A : Matrix n n R} {w : n → ℤ}
    (hw : A.PairsOppositeWeights w) (f : ℤ → R) :
    diagonal (fun i ↦ f (w i)) * A = A * diagonal (fun i ↦ f (-w i)) := by
  ext a b
  by_cases hab : w a + w b = 0
  · simp [show w a = -w b by omega, mul_comm]
  · simp [hw.apply_eq_zero hab]

variable [CommRing R] {A : Matrix n n R} {w : n → ℤ}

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
  · obtain ⟨u, rfl⟩ := hA
    rw [← coe_units_inv]
    exact units_inv_apply_eq_zero_of_apply_eq_zero (f := w) (g := fun i ↦ -w i)
      (fun i j h ↦ hw.apply_eq_zero (by omega)) (by omega)
  · rw [nonsing_inv_apply_not_isUnit A ((isUnit_iff_isUnit_det A).not.1 hA), Matrix.zero_apply]

/-- For an invertible `A` over a nontrivial ring, each set of weights occurs as often as its
negative. -/
theorem card_subtype_eq [Nontrivial R] (hw : A.PairsOppositeWeights w) (hA : IsUnit A)
    (P : ℤ → Prop) [DecidablePred P] :
    Fintype.card {i : n // P (w i)} = Fintype.card {i : n // P (-w i)} := by
  -- For every `Q`, the block of `A` with rows of weight in `-Q` and columns of weight in `Q` has a
  -- right inverse, the corresponding block of `A⁻¹`, so `|{-w ∈ Q}| ≤ |{w ∈ Q}|`.
  have hle (Q : ℤ → Prop) [DecidablePred Q] :
      Fintype.card {i : n // Q (-w i)} ≤ Fintype.card {i : n // Q (w i)} := by
    have h := toBlock_mul_eq_add (fun i ↦ Q (-w i)) (fun i ↦ Q (w i)) (fun i ↦ Q (-w i)) A A⁻¹
    have h0 : A.toBlock (fun i ↦ Q (-w i)) (fun i ↦ ¬Q (w i)) = 0 := by
      ext a b
      rw [toBlock_apply, Matrix.zero_apply]
      exact hw.apply_eq_zero fun hab ↦
        b.property (by have := a.property; rwa [show w b = -w a by omega])
    rw [mul_nonsing_inv A ((isUnit_iff_isUnit_det A).1 hA), toBlock_one_self, h0,
      Matrix.zero_mul, add_zero] at h
    exact card_le_card_of_mul_eq_one h.symm
  exact le_antisymm (by simpa using hle fun t ↦ P (-t)) (hle P)

end PairsOppositeWeights

end Matrix
