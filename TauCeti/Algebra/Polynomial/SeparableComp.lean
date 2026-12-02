/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable

/-!
# Separability after polynomial substitution

For a separable outer polynomial, the only additional obstruction comes from the
derivative of the inner polynomial.
-/

public section

namespace Polynomial

/-- A substitution in a separable polynomial stays separable exactly when its result
is coprime to the derivative of the substituted polynomial. -/
theorem Separable.comp_iff_isCoprime_derivative {R : Type*} [CommSemiring R]
    {f : R[X]} (hf : f.Separable) (g : R[X]) :
    (f.comp g).Separable ↔ IsCoprime (f.comp g) g.derivative := by
  rw [Separable, derivative_comp, IsCoprime.mul_right_iff]
  exact and_iff_left (IsCoprime.map hf (compRingHom g))

/-- In characteristic dividing `q`, the Artin–Schreier substitution `X^q - X`
preserves separability. -/
theorem Separable.comp_X_pow_sub_X_of_natCast_eq_zero {R : Type*} [CommRing R]
    {f : R[X]} (hf : f.Separable) {q : ℕ} (hq : (q : R) = 0) :
    (f.comp (X ^ q - X)).Separable := by
  rw [hf.comp_iff_isCoprime_derivative, derivative_sub, derivative_X_pow, derivative_X,
    hq, map_zero, zero_mul, zero_sub]
  exact ⟨0, -1, by simp⟩

end Polynomial
