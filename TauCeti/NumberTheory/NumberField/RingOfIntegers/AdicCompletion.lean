/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.RingTheory.AdicCompletion.Localization.Away

/-!
# Prime-adic completions of localized rings of integers

Let `K` be a number field, let `Δ` be an integer, and let `R = 𝓞 K[1/Δ]`. The completion of `R` at a
prime number `p` is nonzero exactly when `p` does not divide `Δ`.

## Main results

* `NumberField.RingOfIntegers.subsingleton_adicCompletion_away_iff`: the `p`-adic completion of
  `𝓞 K[1/Δ]` is zero exactly when `p` divides `Δ`.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, *The Habiro ring of a number field*,
  Remark 1.2.
-/

public section

namespace NumberField.RingOfIntegers

/-- Let `R` be the localization of the ring of integers of `K` away from an integer `Δ`. The
completion of `R` at a prime number `p` is zero exactly when `p` divides `Δ`. -/
theorem subsingleton_adicCompletion_away_iff {K : Type*} [Field K] [NumberField K] (Δ : ℤ)
    (R : Type*) [CommRing R] [Algebra (𝓞 K) R] [IsLocalization.Away (Δ : 𝓞 K) R] {p : ℕ}
    (hp : p.Prime) :
    Subsingleton (AdicCompletion (Ideal.span {(p : R)}) R) ↔ (p : ℤ) ∣ Δ := by
  have : IsLocalization.Away (algebraMap ℤ (𝓞 K) Δ) R := by simpa
  simpa using IsLocalization.Away.subsingleton_adicCompletion_iff_dvd (A := 𝓞 K) Δ R
    (Nat.prime_iff_prime_int.1 hp)

end NumberField.RingOfIntegers
