/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Primorial

/-!
# Coprimality to a primorial

The primorial `m#` is the product of the primes `p ≤ m`, so a natural number is coprime to it
exactly when it has no prime factor `p ≤ m`. This is the form in which sieves use the primorial:
the integers coprime to `m#` are the integers that survive sifting by the primes up to `m`.

## Main results

* `Nat.coprime_primorial_iff`: `n` is coprime to `m#` exactly when no prime `p ≤ m` divides `n`.
-/

public section

namespace Nat

/-- A natural number is coprime to the primorial `m#` exactly when no prime `p ≤ m` divides
it. -/
theorem coprime_primorial_iff {n m : ℕ} :
    n.Coprime (primorial m) ↔ ∀ p : ℕ, p.Prime → p ≤ m → ¬p ∣ n := by
  rw [← not_not (a := n.Coprime (primorial m)), Nat.Prime.not_coprime_iff_dvd]
  refine ⟨fun h p hp hpm hpn ↦ h ⟨p, hp, hpn, hp.dvd_primorial_iff.2 hpm⟩, ?_⟩
  rintro h ⟨p, hp, hpn, hpm⟩
  exact h p hp (hp.dvd_primorial_iff.1 hpm) hpn

/-- A single least-prime-factor test for surviving the primorial sieve.
The unit always survives, even though its least factor is one. -/
theorem coprime_primorial_iff_lt_minFac {n m : ℕ} :
    n.Coprime (primorial m) ↔ n = 1 ∨ m < n.minFac := by
  rw [coprime_primorial_iff]
  constructor
  · intro h
    by_cases hn : n = 1
    · exact .inl hn
    exact .inr (lt_of_not_ge fun hm ↦ h _ (minFac_prime hn) hm (minFac_dvd n))
  · rintro (rfl | hm) p hp hpm hpn
    · exact hp.not_dvd_one hpn
    · exact hm.not_ge ((minFac_le_of_dvd hp.two_le hpn).trans hpm)

/-- `35 = 5 * 7` is coprime to `4# = 6` and not to `5# = 30`. -/
example : Nat.Coprime 35 (primorial 4) ∧ ¬Nat.Coprime 35 (primorial 5) := by decide

end Nat
