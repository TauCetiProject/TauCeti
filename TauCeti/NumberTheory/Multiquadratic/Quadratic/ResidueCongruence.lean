/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.Quadratic.Ramification
public import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.NumberTheory.LegendreSymbol.CongruentToOne

/-!
# Radicands of a quadratic field modulo a prime congruent to one modulo the ramified primes

Let `K = ℚ(√d)` with `d` squarefree, and let `q ≡ 1 (mod 8)` be a prime with `q ≡ 1 (mod s)` for
every other prime `s` ramifying in `K`. The odd prime factors of `d` ramify in `K`, so `q` is
congruent to one modulo each of them other than itself, and `d` is a square modulo `q`
(`TauCeti.isSquare_intCast_zmod_of_forall_mod_eq_one`). When moreover `q ∤ d`, a Frobenius element
at `q` then fixes `√d` (`NumberField.isArithFrobAt_apply_sqrt_eq_self_iff`), so `q` splits
completely in `K`.

## Main results

* `TauCeti.Multiquadratic.isSquare_intCast_zmod_of_forall_mem_ramifiedPrimes`: for a prime
  `q ≡ 1 (mod 8)` with `q ≡ 1 (mod s)` for every other prime `s` ramified in `ℚ(√d)`, `d` is a
  square modulo `q`.
-/

public section

open Polynomial
open scoped NumberField

namespace TauCeti.Multiquadratic

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}

/-- **The radicand modulo a prime congruent to one modulo the ramified primes.** Let
`K = ℚ(√d)` with `d` squarefree, and let `q` be a prime with `q ≡ 1 (mod 8)` and `q ≡ 1 (mod s)`
for every prime `s ≠ q` ramified in `K`. Then `d` is a square modulo `q`. -/
theorem isSquare_intCast_zmod_of_forall_mem_ramifiedPrimes (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) {q : ℕ} [Fact q.Prime]
    (hq : q % 8 = 1) (hram : ∀ s ∈ NumberField.ramifiedPrimes K, s ≠ q → q % s = 1) :
    IsSquare (d : ZMod q) := by
  refine isSquare_intCast_zmod_of_forall_mod_eq_one hq fun s hs hsd hsq ↦ ?_
  rcases eq_or_ne s 2 with rfl | hs2
  · omega
  -- An odd prime factor of the radicand ramifies.
  have hs2' : ¬ (s : ℤ) ∣ 2 := fun h ↦
    hs2 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).1 (by exact_mod_cast h))
  refine hram s (NumberField.mem_ramifiedPrimes_iff.2 ⟨hs, ?_⟩) hsq
  rw [isUnramifiedIn_iff_not_dvd_of_not_dvd_two hmin hgen hsf (Nat.prime_iff_prime_int.1 hs) hs2',
    not_not]
  exact hsd

end TauCeti.Multiquadratic
