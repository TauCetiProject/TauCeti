/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.ClassFieldTheory.Global.QuadraticCharacter.Rat
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm
/-! # Gaussian uniformizer signs at odd primes -/
public section
namespace TauCeti.ClassFieldTheory
open IsDedekindDomain _root_.NumberField Multiquadratic Rat.HeightOneSpectrum
variable (L : Type*) [Field L] [CharZero L] [Algebra.IsQuadraticExtension ℚ L]
  (hD : discr L = -4)
include hD
/-- At an odd prime `p` the Gaussian sign of a uniformizer is `(-1)^((p - 1) / 2)`. -/
theorem finiteNormCharacter_of_discr_eq_neg_four_of_absNorm_ne_two_of_isUniformizer
    (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : Ideal.absNorm v.asIdeal ≠ 2) {π : (v.adicCompletion ℚ)ˣ}
    (hπ : IsUniformizer (v.adicCompletion ℚ) π) :
    (finiteNormCharacter ℚ L v π : ℤ) = (-1) ^ ((Ideal.absNorm v.asIdeal - 1) / 2) := by
  have hp := prime_absNorm_asIdeal v
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two hv)
  have hn : ¬ (Ideal.absNorm v.asIdeal : ℤ) ∣ discr L := by
    rw [hD]
    exact absNorm_not_dvd_of_isPrimeDiscriminant_of_ne_primeDiscriminantPrime v
      isPrimeDiscriminant_neg_four
      (by rwa [primeDiscriminantPrime_of_isEvenPrimeDiscriminant isEvenPrimeDiscriminant_neg_four])
  rw [finiteNormCharacter_eq_fundamentalDiscriminantChar_of_absNorm_not_dvd_discr_of_isUniformizer
    L v hn hπ, ← Int.cast_natCast]
  let p := Ideal.absNorm v.asIdeal
  trans ZMod.χ₄ ((p : ℤ) : ZMod 4)
  · simpa only [fundamentalDiscriminantChar_intCast, hD] using
      fundamentalDiscriminantChar_neg_four p
  rw [Int.cast_natCast, ZMod.χ₄_eq_neg_one_pow ho]
  exact congrArg ((-1 : ℤ) ^ ·) (show p / 2 = (p - 1) / 2 by omega)
end TauCeti.ClassFieldTheory
