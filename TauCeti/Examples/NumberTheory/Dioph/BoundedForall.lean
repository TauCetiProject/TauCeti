/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Dioph.BoundedForall
public import Mathlib.Data.Nat.Prime.Defs

/-!
# The set of prime numbers is Diophantine

A number `p` is prime when `2 ≤ p` and every `i < p` other than `1` leaves a nonzero remainder
`p % i`. The second condition is a bounded universal quantifier over a Diophantine condition, so it
is Diophantine by `Dioph.vec_forall_lt_dioph`, although its description by divisions has a
number of witnesses growing with `p`. For `i = 0` the remainder is `p % 0 = p`, which is not zero.
-/

public section

namespace TauCeti.Examples.Dioph

open _root_.Dioph Vector3

open scoped Vector3

/-- The set of prime numbers is Diophantine. -/
theorem dioph_prime : Dioph {v : Vector3 ℕ 1 | (v &0).Prime} := by
  refine (D.2 D≤ D&0 D∧ vec_forall_lt_dioph (D&0)
    (D&0 D= D.1 D∨ D&1 D% D&0 D≠ D.0)).ext fun v ↦ ?_
  have h (p : ℕ) : p.Prime ↔ 2 ≤ p ∧ ∀ i < p, i = 1 ∨ p % i ≠ 0 := by
    simp only [Nat.prime_def_lt, Nat.dvd_iff_mod_eq_zero, imp_iff_or_not, ne_eq]
  exact (h _).symm

end TauCeti.Examples.Dioph
