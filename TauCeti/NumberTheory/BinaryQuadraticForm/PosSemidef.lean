/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.BinaryQuadraticForm.NormalizedAction.Basic
import TauCeti.Algebra.QuadraticDiscriminant

/-!
# Positive semidefinite binary quadratic forms

Over a linearly ordered commutative ring, a binary form is positive semidefinite exactly when its
two diagonal coefficients are nonnegative and its discriminant is nonpositive. The normalized
change of variables used in Siegel Fourier expansions preserves this cone for positive determinant
and exchanges it with the negative semidefinite cone for negative determinant.
-/

public section

open Matrix
open scoped MatrixGroups

namespace TauCeti.BinaryQuadraticForm

variable {R : Type*}

/-- A binary quadratic form is positive semidefinite if every value it represents is nonnegative. -/
def PosSemidef [Semiring R] [LE R] (Q : BinaryQuadraticForm R) : Prop :=
  ∀ x y, 0 ≤ Q.eval x y

/-- Pointwise nonnegativity characterizes positive semidefiniteness. -/
theorem posSemidef_def [Semiring R] [LE R] (Q : BinaryQuadraticForm R) :
    Q.PosSemidef ↔ ∀ x y, 0 ≤ Q.eval x y := (Iff.rfl)

/-- Every value of a positive semidefinite binary quadratic form is nonnegative. -/
theorem PosSemidef.eval_nonneg [Semiring R] [LE R] {Q : BinaryQuadraticForm R}
    (hQ : Q.PosSemidef) (x y : R) : 0 ≤ Q.eval x y := hQ x y

section OrderedSemiring

variable [Semiring R] [Preorder R]

/-- The zero binary quadratic form is positive semidefinite. -/
@[simp] theorem PosSemidef.zero : (0 : BinaryQuadraticForm R).PosSemidef := by
  intro x y
  simp

/-- Sums of positive semidefinite binary quadratic forms are positive semidefinite. -/
theorem PosSemidef.add [AddLeftMono R] {Q P : BinaryQuadraticForm R}
    (hQ : Q.PosSemidef) (hP : P.PosSemidef) : (Q + P).PosSemidef := by
  intro x y
  simpa only [eval_add] using add_nonneg (hQ x y) (hP x y)

end OrderedSemiring

section LinearOrderedRing

variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The coefficient criterion for positive semidefiniteness, including forms of rank at most one. -/
theorem posSemidef_iff (Q : BinaryQuadraticForm R) :
    Q.PosSemidef ↔ 0 ≤ Q.a ∧ 0 ≤ Q.c ∧ Q.discrim ≤ 0 := by
  constructor
  · intro hQ
    refine ⟨by simpa using hQ 1 0, by simpa using hQ 0 1, ?_⟩
    rw [discrim_def]
    by_contra! hd
    obtain ⟨x, y, hneg⟩ := exists_neg_of_discrim_pos hd
    exact hneg.not_ge (by simpa only [eval_def] using hQ x y)
  · rintro ⟨ha, hc, hd⟩ x y
    rw [eval_def, discrim_def] at *
    rcases ha.eq_or_lt with ha | ha
    · have hb : Q.b = 0 := by simpa [_root_.discrim, ← ha] using hd
      simpa [← ha, hb] using mul_nonneg hc (sq_nonneg y)
    · exact nonneg_of_discrim_le_zero ha hd x y

/-- Normalized change of variables of positive determinant preserves positive semidefiniteness. -/
theorem PosSemidef.normalizedAction {Q : BinaryQuadraticForm R} (hQ : Q.PosSemidef)
    {M : GL (Fin 2) R} (hM : 0 < (M.det : R)) : (Q.normalizedAction M).PosSemidef := by
  intro x y
  rw [eval_normalizedAction]
  exact mul_nonneg (Units.inv_pos.mpr hM).le (hQ _ _)

/-- A normalized change of variables of positive determinant preserves and reflects membership
in the positive semidefinite cone. -/
@[simp] theorem posSemidef_normalizedAction_iff {Q : BinaryQuadraticForm R} {M : GL (Fin 2) R}
    (hM : 0 < (M : Matrix (Fin 2) (Fin 2) R).det) :
    (Q.normalizedAction M).PosSemidef ↔ Q.PosSemidef := by
  rw [← GeneralLinearGroup.val_det_apply] at hM
  refine ⟨fun h ↦ ?_, fun h ↦ h.normalizedAction hM⟩
  have hInv : 0 < ((M⁻¹).det : R) := by simpa only [map_inv, Units.inv_pos] using hM
  simpa only [← normalizedAction_mul, inv_mul_cancel, normalizedAction_one] using
    h.normalizedAction hInv

/-- A normalized change of variables of negative determinant sends the negative semidefinite
cone onto the positive semidefinite cone. -/
@[simp] theorem posSemidef_normalizedAction_iff_of_det_neg {Q : BinaryQuadraticForm R}
    {M : GL (Fin 2) R} (hM : (M : Matrix (Fin 2) (Fin 2) R).det < 0) :
    (Q.normalizedAction M).PosSemidef ↔ (-Q).PosSemidef := by
  rw [← GeneralLinearGroup.val_det_apply] at hM
  constructor
  · intro h
    have hn : (-((Q.normalizedAction M).normalizedAction M⁻¹)).PosSemidef := by
      intro x y
      rw [eval_neg, eval_normalizedAction, map_inv, inv_inv, neg_nonneg]
      exact mul_nonpos_of_nonpos_of_nonneg hM.le (h _ _)
    simpa only [← normalizedAction_mul, inv_mul_cancel, normalizedAction_one] using hn
  · intro h x y
    rw [eval_normalizedAction]
    exact mul_nonneg_of_nonpos_of_nonpos (Units.inv_neg.mpr hM).le
      (by simpa only [eval_neg, neg_nonneg] using h.eval_nonneg _ _)

end LinearOrderedRing

end TauCeti.BinaryQuadraticForm
