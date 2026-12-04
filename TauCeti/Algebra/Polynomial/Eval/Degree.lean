/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Rescaling the variable of a polynomial

Substituting `C q * X` for the variable of a polynomial scales coefficients by powers of `q` and
scales the evaluation point by `f q` when the evaluation point commutes with the image of `f`:

* `Polynomial.monomial_comp_C_mul_X`: `(monomial n a).comp (C q * X) = monomial n (a * q ^ n)`.
* `Polynomial.eval₂_comp_C_mul_X`: `(Q.comp (C c * X)).eval₂ f β = Q.eval₂ f (f c * β)` whenever
  `β` commutes with every `f a`.
-/

public section

namespace Polynomial

variable {R : Type*} [Semiring R]

/-- Rescaling the variable of a monomial: `(a Xⁿ)(qX) = a qⁿ Xⁿ`. -/
theorem monomial_comp_C_mul_X (q a : R) (n : ℕ) :
    (monomial n a).comp (C q * X) = monomial n (a * q ^ n) := by
  ext k
  simp only [comp_C_mul_X_coeff, coeff_monomial, Finsupp.single_apply]
  split_ifs with h
  · rw [h]
  · rw [zero_mul]

/-- Evaluating `Q.comp (C c * X)` at an element `β` that commutes with the image of `f` equals
evaluating `Q` at `f c * β`. -/
theorem eval₂_comp_C_mul_X {S : Type*} [Semiring S] {f : R →+* S} {β : S}
    (hcomm : ∀ a : R, Commute (f a) β) (Q : R[X]) (c : R) :
    (Q.comp (C c * X)).eval₂ f β = Q.eval₂ f (f c * β) := by
  let φ : R[X] →+* S := eval₂RingHom' f β hcomm
  have hφC : φ.comp C = f := RingHom.ext fun a ↦ eval₂_C f β
  calc
    (Q.comp (C c * X)).eval₂ f β = Q.eval₂ (φ.comp C) (φ (C c * X)) := Q.hom_eval₂ C φ (C c * X)
    _ = Q.eval₂ f (f c * β) := by simp [hφC, map_mul φ, φ]

end Polynomial
