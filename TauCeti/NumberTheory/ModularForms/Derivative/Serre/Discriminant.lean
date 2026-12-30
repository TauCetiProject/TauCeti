/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.NumberTheory.ModularForms.Discriminant

/-!
# The Serre derivative of powers of the discriminant

This file records the vanishing of the weight-`12n` Serre derivative of `Δⁿ`.
-/

public section

open Complex UpperHalfPlane ModularForm
open scoped Manifold

namespace TauCeti

open Derivative

-- Keep this as a rewrite lemma: `serreDerivative_eq` already simplifies its left-hand side.
/-- The weight-`12n` Serre derivative annihilates the `n`-th power of the discriminant. -/
theorem serreDerivative_discriminant_pow (n : ℕ) :
    serreDerivative (12 * n : ℂ) (ModularForm.discriminant ^ n) = 0 := by
  have hΔ : MDiff ModularForm.discriminant := by
    rw [← CuspForm.coe_discriminant]
    exact CuspForm.discriminant.holo'
  ext z
  rw [serreDerivative_apply,
    normalizedDerivOfComplex_pow _ n hΔ,
    ModularForm.normalizedDerivOfComplex_discriminant]
  cases n with
  | zero => simp
  | succ n => simp [pow_succ]; ring

end TauCeti
