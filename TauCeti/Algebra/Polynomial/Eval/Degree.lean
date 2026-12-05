/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Rescaling the variable of a polynomial

Substituting `C q * X` for the variable of a polynomial scales coefficients by powers of `q` and
scales the evaluation point by `f q` when the evaluation point commutes with `f q`:

* `Polynomial.monomial_comp_C_mul_X`: `(monomial n a).comp (C q * X) = monomial n (a * q ^ n)`.
* `Polynomial.eval₂_comp_C_mul_X_of_pow_eq`: `(Q.comp (C c * X)).eval₂ f β = Q.eval₂ f β'`
  whenever `β' ^ n = f (c ^ n) * β ^ n` for all `n`.
* `Polynomial.eval₂_comp_C_mul_X`: `(Q.comp (C c * X)).eval₂ f β = Q.eval₂ f (f c * β)` whenever
  `f c` commutes with `β`.

## Provenance

`Polynomial.eval₂_comp_C_mul_X` is adapted from grh-lean
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), `src/Lib/PadicHodge/Characters.lean`
(`New.GaloisRep.eval₂_comp_C_mul_X`).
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

/-- Evaluating `Q.comp (C c * X)` at `β` equals evaluating `Q` at `β'` whenever the powers of `β'`
satisfy `β' ^ n = f (c ^ n) * β ^ n` for all `n`. -/
theorem eval₂_comp_C_mul_X_of_pow_eq {S : Type*} [Semiring S] {f : R →+* S} {β β' : S} {c : R}
    (hpow : ∀ n : ℕ, β' ^ n = f (c ^ n) * β ^ n) (Q : R[X]) :
    (Q.comp (C c * X)).eval₂ f β = Q.eval₂ f β' := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp only [add_comp, eval₂_add, hp, hq]
  | monomial n a =>
    rw [monomial_comp_C_mul_X]
    simp [hpow n, mul_assoc]

/-- Evaluating `Q.comp (C c * X)` at an element `β` that commutes with `f c` equals evaluating `Q`
at `f c * β`. -/
theorem eval₂_comp_C_mul_X {S : Type*} [Semiring S] {f : R →+* S} {β : S} {c : R}
    (hcomm : Commute (f c) β) (Q : R[X]) :
    (Q.comp (C c * X)).eval₂ f β = Q.eval₂ f (f c * β) :=
  eval₂_comp_C_mul_X_of_pow_eq (fun n ↦ by rw [hcomm.mul_pow, map_pow]) Q

end Polynomial
