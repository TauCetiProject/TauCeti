/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Commute.Units

/-!
# Commutation under conjugation by a unit

Two elements of a monoid commute if and only if their conjugates by the same unit commute.
-/

public section

/-- Conjugation by a unit preserves and reflects commutation. -/
@[simp] theorem Units.commute_conj_iff {M : Type*} [Monoid M] (u : Mˣ) {a b : M} :
    Commute ((u : M) * a * ↑u⁻¹) ((u : M) * b * ↑u⁻¹) ↔ Commute a b := by
  have he (x y : M) :
      (u : M) * x * ↑u⁻¹ * ((u : M) * y * ↑u⁻¹) = (u : M) * (x * y) * ↑u⁻¹ := by
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [commute_iff_eq, commute_iff_eq, he, he, (u⁻¹).mul_left_inj, u.mul_right_inj]
