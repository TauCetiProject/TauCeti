/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Divisibility of powers from prime divisors

If `0 < n ≤ 2 ^ j`, then every prime in `n` occurs to exponent at most `j`.
Thus `n` divides `m ^ j` whenever each prime dividing `n` divides `m`.

Since `q ∣ N ^ q` whenever every prime factor of `q > 0` divides `N`, an element coprime to `N`
is then coprime to `q` (`IsCoprime.of_primeFactors_subset`).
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

/-- **Coprimality passes to a number whose prime factors divide `N`**: if every prime factor of
`q > 0` divides `N`, an element coprime to `N` is coprime to `q`, since `q ∣ N ^ q`. -/
theorem IsCoprime.of_primeFactors_subset {R : Type*} [CommSemiring R] {a : R} {N q : ℕ}
    (h : IsCoprime a (N : R)) (hq : 0 < q) (hqN : q.primeFactors ⊆ N.primeFactors) :
    IsCoprime a (q : R) := by
  rcases eq_or_ne N 0 with rfl | hN
  · obtain rfl : q = 1 := (Nat.primeFactors_eq_empty.mp
      (Finset.subset_empty.mp (by simpa using hqN))).resolve_left hq.ne'
    simpa using isCoprime_one_right (x := a)
  · have hdvd : ((q : ℕ) : R) ∣ ((N ^ q : ℕ) : R) :=
      Nat.cast_dvd_cast ((Nat.dvd_pow_self_iff hq.ne' hN).mpr hqN)
    rw [Nat.cast_pow] at hdvd
    exact h.pow_right.of_isCoprime_of_dvd_right hdvd
