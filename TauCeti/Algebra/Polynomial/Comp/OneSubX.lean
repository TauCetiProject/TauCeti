/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# The substitution `X ↦ 1 - X`

The substitution `X ↦ 1 - X` is an involution of `R[X]`, so it sends only `0` to `0`, and it
preserves the degree. These are the analogues for the reflection about `1/2` of Mathlib's
`Polynomial.comp_neg_X_comp_neg_X` and `Polynomial.natDegree_comp_neg_X` for the reflection about
`0`. They are used to rewrite polynomial differential operators in the variable `1 - X`, which
exchanges the singular points `0` and `1`.
-/

public section

namespace Polynomial

variable {R : Type*}

/-- The substitution `X ↦ 1 - X` is an involution. -/
@[simp]
theorem comp_one_sub_X_comp_one_sub_X [CommRing R] (p : R[X]) :
    (p.comp (1 - X)).comp (1 - X) = p := by
  rw [comp_assoc, sub_comp, one_comp, X_comp, sub_sub_cancel, comp_X]

/-- The substitution `X ↦ 1 - X` sends only the zero polynomial to zero. -/
@[simp]
theorem comp_one_sub_X_eq_zero_iff [CommRing R] {p : R[X]} : p.comp (1 - X) = 0 ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, zero_comp]⟩
  rw [← comp_one_sub_X_comp_one_sub_X p, h, zero_comp]

/-- The substitution `X ↦ 1 - X` preserves the degree. -/
@[simp]
theorem natDegree_comp_one_sub_X [Ring R] {p : R[X]} :
    (p.comp (1 - X)).natDegree = p.natDegree := by
  nontriviality R
  rcases eq_or_ne p 0 with rfl | hp
  · rw [zero_comp]
  have hlc : (1 - X : R[X]).leadingCoeff = -1 := by
    rw [sub_eq_add_neg, leadingCoeff_add_of_degree_lt (by simp), leadingCoeff_neg, leadingCoeff_X]
  have hdeg : (1 - X : R[X]).natDegree = 1 := by
    rw [sub_eq_add_neg, natDegree_add_eq_right_of_degree_lt (by simp), natDegree_neg, natDegree_X]
  rw [natDegree_comp_eq_of_mul_ne_zero (by simp [hlc, hp]), hdeg, mul_one]

end Polynomial
