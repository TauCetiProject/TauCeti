/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.NumberTheory.ModularForms.Discriminant

/-!
# The Serre derivative of powers of the discriminant

The Serre derivative annihilates the discriminant and each power in its own weight.
-/

public section

open scoped Manifold
open UpperHalfPlane ModularForm EisensteinSeries

namespace TauCeti

/-- The Serre derivative of the power `Δ ^ m` in its weight `12 * m` vanishes. -/
theorem serreDerivative_discriminant_pow (m : ℕ) :
    Derivative.serreDerivative (12 * (m : ℂ)) (discriminant ^ m) = 0 := by
  induction m with
  | zero =>
      rw [Nat.cast_zero, mul_zero, pow_zero]
      ext z
      simp only [Derivative.serreDerivative_apply, zero_mul, sub_zero]
      rw [Pi.one_def, Derivative.normalizedDerivOfComplex_const]
  | succ m ih =>
      have hΔ : MDiff (discriminant : ℍ → ℂ) := CuspForm.discriminant.holo'
      rw [Nat.cast_succ, mul_add, mul_one, pow_succ,
        Derivative.serreDerivative_mul _ _ (hΔ.pow m) hΔ,
        ModularForm.serreDerivative_discriminant, ih, zero_mul, mul_zero, zero_add]

end TauCeti
