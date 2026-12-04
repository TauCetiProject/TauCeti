/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Quasi-periodic functions of a real variable in Floquet form

A function `w : ℝ → ℂ` with `w(x + T) = e^{iνT} w(x)` for every `x` is the product of the
exponential `e^{iνx}` and a `T`-periodic function, and conversely
(`TauCeti.forall_add_eq_exp_mul_iff_exists_periodic`). This is the *Floquet form* of solutions of
linear differential equations with periodic coefficients.
-/

public section

open Complex

namespace TauCeti

/-- **Floquet form.** A function `w : ℝ → ℂ` satisfies `w(x + T) = e^{iνT} w(x)` for all `x` iff
it is `e^{iνx} P(x)` for a `T`-periodic `P`. -/
theorem forall_add_eq_exp_mul_iff_exists_periodic (w : ℝ → ℂ) (T : ℝ) (ν : ℂ) :
    (∀ x, w (x + T) = exp (T * ν * I) * w x) ↔
      ∃ P : ℝ → ℂ, Function.Periodic P T ∧ ∀ x, w x = exp (x * ν * I) * P x := by
  constructor
  · intro h
    refine ⟨fun x ↦ exp (-(x * ν * I)) * w x, fun x ↦ ?_, fun x ↦ ?_⟩
    · dsimp only
      rw [h x, ← mul_assoc, ← exp_add]
      congr 2
      push_cast
      ring
    · rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  · rintro ⟨P, hP, hw⟩ x
    rw [hw, hw, hP x, ← mul_assoc, ← exp_add]
    congr 2
    push_cast
    ring

end TauCeti
