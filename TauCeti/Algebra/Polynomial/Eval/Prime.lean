/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.PrimeFin

/-!
# Integer polynomials and their values at the primes

A polynomial with integer coefficients is determined by its values at the primes, because there
are infinitely many of them, and so is its divisibility by a power of the variable: `X ^ n`
divides `f` exactly when `p ^ n` divides `f(p)` for every prime `p`. The second statement is what
allows a counting function known to be `f(p) / p ^ n` at every prime `p` to be recognised as an
integer polynomial in `p`.

## Main results

* `Polynomial.eq_of_forall_prime_eval_eq`: integer polynomials that agree at every prime are
  equal.
* `Polynomial.X_pow_dvd_iff_forall_prime_pow_dvd_eval`: `X ^ n ∣ f` if and only if
  `p ^ n ∣ f(p)` for every prime `p`.
-/

public section

namespace Polynomial

/-- Two integer polynomials that agree at every prime are equal. -/
theorem eq_of_forall_prime_eval_eq {f g : ℤ[X]}
    (h : ∀ p : ℕ, p.Prime → f.eval (p : ℤ) = g.eval (p : ℤ)) : f = g :=
  eq_of_infinite_eval_eq f g <|
    (Nat.infinite_setOfPred_prime.image Nat.cast_injective.injOn).mono <| by
      rintro _ ⟨p, hp, rfl⟩
      exact h p hp

/-- An integer polynomial `f` is divisible by `X ^ n` exactly when `f(p)` is divisible by `p ^ n`
for every prime `p`. -/
theorem X_pow_dvd_iff_forall_prime_pow_dvd_eval {f : ℤ[X]} {n : ℕ} :
    X ^ n ∣ f ↔ ∀ p : ℕ, p.Prime → (p : ℤ) ^ n ∣ f.eval (p : ℤ) := by
  refine ⟨fun h p _ ↦ by simpa using eval_dvd (x := (p : ℤ)) h, fun h ↦ ?_⟩
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    -- Every prime divides `f(0)`, as `f(p) ≡ f(0)` modulo `p`; so `f(0) = 0`.
    have h0 : f.eval 0 = 0 := by
      obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes ((f.eval 0).natAbs + 1)
      have hsub : (p : ℤ) ∣ f.eval (p : ℤ) - f.eval 0 := by
        simpa using sub_dvd_eval_sub (p : ℤ) 0 f
      have hdvd : (p : ℤ) ∣ f.eval 0 :=
        (dvd_iff_dvd_of_dvd_sub hsub).1 ((dvd_pow_self _ n.succ_ne_zero).trans (h p hp))
      exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by simpa using hle)
    obtain ⟨g, rfl⟩ := X_dvd_iff.2 ((coeff_zero_eq_eval_zero f).trans h0)
    rw [pow_succ']
    refine mul_dvd_mul_left X (ih fun p hp ↦ ?_)
    have := h p hp
    rw [eval_mul, eval_X, pow_succ'] at this
    exact Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hp.ne_zero) this

end Polynomial
