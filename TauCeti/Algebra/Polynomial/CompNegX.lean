/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.EraseLead

/-!
# Coefficients of `p(-X)`

The coefficients of `p(-X)` are those of `p` with alternating signs
(`Polynomial.coeff_comp_neg_X`), and erasing the leading term commutes with `X ↦ -X`
(`Polynomial.eraseLead_comp_neg_X`).
-/

public section

namespace Polynomial

variable {R : Type*} [Ring R]

/-- The coefficients of `p(-X)` are those of `p` with alternating signs. -/
@[simp]
theorem coeff_comp_neg_X (p : R[X]) (n : ℕ) :
    (p.comp (-X)).coeff n = (-1) ^ n * p.coeff n := by
  have hX : (-X : R[X]) = C (-1) * X := by simp
  rw [hX, comp_C_mul_X_coeff, ((Commute.neg_one_left _).pow_left n).eq]

/-- Erasing the leading term commutes with the substitution `X ↦ -X`. -/
@[simp]
theorem eraseLead_comp_neg_X (p : R[X]) : (p.comp (-X)).eraseLead = p.eraseLead.comp (-X) := by
  ext n
  simp only [eraseLead_coeff, coeff_comp_neg_X, natDegree_comp_neg_X]
  split_ifs <;> simp

end Polynomial
