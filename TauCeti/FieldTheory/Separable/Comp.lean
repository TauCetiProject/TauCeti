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
derivative of the inner polynomial. For the inner polynomial `X ^ q - X` in characteristic dividing
`q` there is no obstruction, so the Artin–Schreier polynomials `X ^ q - X - u` are separable
(`Polynomial.separable_X_pow_sub_X_sub_C`).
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
  rw [hf.comp_iff_isCoprime_derivative]
  simpa [derivative_X_pow, hq] using (isCoprime_one_right (x := f.comp (X ^ q - X))).neg_right

/-- In characteristic dividing `q`, the Artin–Schreier polynomial `X ^ q - X - u` is separable. -/
theorem separable_X_pow_sub_X_sub_C {R : Type*} [CommRing R] {q : ℕ} (hq : (q : R) = 0) (u : R) :
    (X ^ q - X - C u).Separable := by
  simpa using (separable_X_sub_C (x := u)).comp_X_pow_sub_X_of_natCast_eq_zero hq

/-- In characteristic dividing `q`, the equation `(X^q - X)^n = c` is separable whenever
`c` and the image of `n` in the field are nonzero. -/
theorem separable_X_pow_sub_X_pow_sub_C {F : Type*} [Field F] {n q : ℕ} (hn : (n : F) ≠ 0)
    (hq : (q : F) = 0) {c : F} (hc : c ≠ 0) : (((X ^ q - X) ^ n - C c) : F[X]).Separable := by
  simpa using (separable_X_pow_sub_C c hn hc).comp_X_pow_sub_X_of_natCast_eq_zero hq

end Polynomial
