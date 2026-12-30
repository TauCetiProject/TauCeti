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
# Polynomials and their values at the primes

A polynomial over an integral domain of characteristic zero is determined by its values at the
primes, because there are infinitely many of them.

## Main results

* `Polynomial.eq_of_forall_prime_eval_eq`: polynomials over a domain of characteristic zero that
  agree at every prime are equal.
-/

public section

namespace Polynomial

/-- Two polynomials over a domain of characteristic zero that agree at every prime are equal. -/
theorem eq_of_forall_prime_eval_eq {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {f g : R[X]}
    (h : ∀ p : ℕ, p.Prime → f.eval (p : R) = g.eval (p : R)) : f = g :=
  eq_of_infinite_eval_eq f g <|
    (Nat.infinite_setOfPred_prime.image Nat.cast_injective.injOn).mono <| by
      rintro _ ⟨p, hp, rfl⟩
      exact h p hp

end Polynomial
