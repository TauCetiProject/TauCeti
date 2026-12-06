/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Divisibility of powers from prime divisors

If `0 < n ≤ 2 ^ j`, then every prime in `n` occurs to exponent at most `j`.
Thus `n` divides `m ^ j` whenever each prime dividing `n` divides `m`.
-/

public section

namespace Nat

/-- If `n` is nonzero and at most `2 ^ j`, and every prime dividing `n` divides `m`,
then `n` divides `m ^ j`. -/
theorem dvd_pow_of_le_two_pow_of_forall_prime_dvd (n : ℕ) {m j : ℕ} (hn : n ≠ 0)
    (hj : n ≤ 2 ^ j) (h : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m) : n ∣ m ^ j := by
  refine (dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p k hp hpk ↦ ?_
  rcases k with _ | k
  · simp
  have hle : n.factorization p ≤ j :=
    factorization_le_of_le_pow (hj.trans (Nat.pow_le_pow_left hp.two_le j))
  have hkj := ((hp.pow_dvd_iff_le_factorization hn).mp hpk).trans hle
  have hpm := h p hp ((dvd_pow_self p (Nat.succ_ne_zero k)).trans hpk)
  exact (pow_dvd_pow p hkj).trans (pow_dvd_pow_of_dvd hpm j)

end Nat
