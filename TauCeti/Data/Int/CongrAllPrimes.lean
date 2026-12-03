/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Filter.Cofinite

/-!
# Integer vanishing and equality from divisibility

An integer with infinitely many natural divisors is zero: some divisor exceeds its absolute
value. In particular, an integer divisible by every prime outside a finite set is zero, and
two integers congruent modulo every prime outside a finite set are equal. "All but finitely
many" is expressed as `∀ᶠ ℓ in Filter.cofinite`.

The exceptions are what make these usable: an argument that produces congruences one prime at a
time is typically forced to omit a characteristic, and may omit it without weakening the
conclusion; `Filter.eventually_cofinite_ne p` discharges a single omitted prime `p`.
`TauCeti.Matrix.eq_quadratic_form_of_det_trace` is such an argument.

## Main results

* `Int.eq_zero_of_infinite_dvd`: an integer divisible by every natural number in an infinite
  set is zero.
* `Int.eq_zero_of_eventually_prime_dvd`: an integer divisible by all but finitely many primes
  is zero.
* `Int.eq_of_eventually_prime_intCast_eq`: two integers agreeing in `ZMod ℓ` for all but finitely
  many primes `ℓ` are equal.

## Provenance

Ported from the AINTLIB `HasseWeil` project (Apache-2.0), revision `513e83879e2f`, file
`HasseWeil/WeilPairing/IntegerSeparation.lean`, declarations `int_eq_zero_of_dvd_all_primes_ne`
and `int_eq_of_congr_all_primes_ne`. The source statements exclude a single prime `p`; here they
are generalized to a cofinite set of primes, the names follow Mathlib's convention of naming after
the conclusion, and the proofs are shortened.
-/

public section

namespace Int

/-- An integer divisible by every natural number in an infinite set is zero. -/
theorem eq_zero_of_infinite_dvd (z : ℤ) {s : Set ℕ} (hs : s.Infinite)
    (hdvd : ∀ n ∈ s, (n : ℤ) ∣ z) : z = 0 := by
  obtain ⟨n, hn, hlt⟩ := hs.exists_gt z.natAbs
  have habs : |z| < (n : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_lt.mpr hlt
  exact Int.eq_zero_of_abs_lt_dvd (hdvd n hn) habs

/-- **An integer divisible by all but finitely many primes is zero.**

The primes outside the finite exceptional set form an infinite set of divisors, so
`Int.eq_zero_of_infinite_dvd` applies. -/
theorem eq_zero_of_eventually_prime_dvd {D : ℤ}
    (h : ∀ᶠ ℓ : ℕ in Filter.cofinite, ℓ.Prime → (ℓ : ℤ) ∣ D) : D = 0 := by
  refine eq_zero_of_infinite_dvd D
    (Nat.infinite_setOfPred_prime.sdiff (Filter.eventually_cofinite.mp h)) ?_
  exact fun ℓ hℓ ↦ not_not.mp hℓ.2 hℓ.1

/-- **Two integers agreeing modulo all but finitely many primes are equal.** -/
theorem eq_of_eventually_prime_intCast_eq {A B : ℤ}
    (h : ∀ᶠ ℓ : ℕ in Filter.cofinite, ℓ.Prime → (A : ZMod ℓ) = (B : ZMod ℓ)) : A = B :=
  (sub_eq_zero.mp <| eq_zero_of_eventually_prime_dvd <| h.mono fun ℓ hℓ hp ↦
    (ZMod.intCast_eq_intCast_iff_dvd_sub A B ℓ).mp (hℓ hp)).symm

end Int
