/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Quaternion.QuotientDeriv
import Mathlib.Algebra.GroupWithZero.Units.Equiv

/-!
# Right quotient derivatives of inverse quaternionic functions

The right slopes of inverse functions at corresponding points must be reciprocal. This is
the only restriction, even when both slopes are prescribed globally. In particular, left
multiplication by the imaginary unit and its inverse give right slopes `i` and `-i`.
Neither map has a left slope anywhere. Thus having a right differentiable inverse cannot
replace the simultaneous left and right derivatives in the reality theorem.

For the quotient convention see O. Dzagnidze, *On the differentiability of quaternion
functions*, arXiv:1203.5619v1, §1, p. 2.
-/

public section

open scoped Quaternion

namespace TauCeti

/-- The right slopes of a map and a left inverse at corresponding points multiply to one,
with the slope of the inverse on the left. -/
theorem HasRightQuotientFDerivAt.mul_eq_one_of_leftInverse {f g : ℍ → ℍ} {q a b : ℍ}
    (hg : HasRightQuotientFDerivAt g (f q) b) (hf : HasRightQuotientFDerivAt f q a)
    (h : Function.LeftInverse g f) : b * a = 1 := by
  have hc := hg.comp q hf
  rw [h.comp_eq_id] at hc
  exact hc.unique (hasRightQuotientFDerivAt_id q)

private theorem realizeRightSlopes {a b : ℍ} (h : b * a = 1) :
    ∃ e : ℍ ≃ ℍ, ⇑e = (a * ·) ∧ ⇑e.symm = (b * ·) ∧
      (∀ q, HasRightQuotientFDerivAt e q a) ∧ ∀ q, HasRightQuotientFDerivAt e.symm q b := by
  have ha : a ≠ 0 := right_ne_zero_of_mul_eq_one h
  have he := Equiv.mulLeft₀_apply a ha
  have hi := Equiv.mulLeft₀_symm_apply a ha
  rw [← eq_inv_of_mul_eq_one_left h] at hi
  refine ⟨Equiv.mulLeft₀ a ha, he, hi, ?_, ?_⟩
  · rw [he]
    exact hasRightQuotientFDerivAt_const_mul a
  · rw [hi]
    exact hasRightQuotientFDerivAt_const_mul b

/-- A pair of quaternions occurs as the constant right slopes of a bijection and its inverse
exactly when their product is one. -/
theorem exists_equiv_hasRightQuotientFDerivAt_symm_iff {a b : ℍ} :
    (∃ e : ℍ ≃ ℍ, (∀ q, HasRightQuotientFDerivAt e q a) ∧
      ∀ q, HasRightQuotientFDerivAt e.symm q b) ↔ b * a = 1 := by
  constructor
  · rintro ⟨e, he, hi⟩
    exact (hi (e 0)).mul_eq_one_of_leftInverse (he 0) e.left_inv
  · intro h
    obtain ⟨e, _, _, he, hi⟩ := realizeRightSlopes h
    exact ⟨e, he, hi⟩

/-- A bijection and its inverse can have nonreal right slopes everywhere and no left slope
anywhere. The slopes here are the first imaginary unit and its negative. -/
theorem exists_equiv_hasRightQuotientFDerivAt_not_leftQuotientDifferentiableAt :
    let i : ℍ := ⟨0, 1, 0, 0⟩
    ∃ e : ℍ ≃ ℍ, ⇑e = (i * ·) ∧ ⇑e.symm = (-i * ·) ∧
      ∀ q, HasRightQuotientFDerivAt e q i ∧
      HasRightQuotientFDerivAt e.symm q (-i) ∧
      ¬LeftQuotientDifferentiableAt e q ∧ ¬LeftQuotientDifferentiableAt e.symm q := by
  intro i
  have hi : -i * i = 1 := by ext <;> simp [i]
  obtain ⟨e, hmul, hinv, he, he'⟩ := realizeRightSlopes hi
  have hne : i.im ≠ 0 := by
    intro h
    simpa [i] using congrArg QuaternionAlgebra.imI h
  refine ⟨e, hmul, hinv, fun q ↦ ⟨he q, he' q, ?_, ?_⟩⟩
  · rw [hmul, leftQuotientDifferentiableAt_iff, not_exists]
    exact not_hasLeftQuotientFDerivAt_const_mul hne q
  · rw [hinv, leftQuotientDifferentiableAt_iff, not_exists]
    exact not_hasLeftQuotientFDerivAt_const_mul (by simpa using hne) q

end TauCeti
