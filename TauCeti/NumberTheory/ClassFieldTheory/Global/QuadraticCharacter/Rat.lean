/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.ClassFieldTheory.Global.QuadraticCharacter.Prime
public import TauCeti.NumberTheory.Multiquadratic.Quadratic.Character
import TauCeti.NumberTheory.ClassFieldTheory.Global.QuadraticCharacter.Principal
import TauCeti.NumberTheory.Chebotarev.RationalRamifiedPrimes
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm
/-! # Local signs for a quadratic field `L/ℚ` of discriminant `D`

At a place of norm `p` with `p ∤ D`, the prime idele class and each uniformizer give `χ_D(p)`.
Other rational primes have sign one there. For negative discriminant the real sign of `-1`
is `-1`. For negative prime discriminant the unique ramified prime also contributes `-1`. -/
public section
open IsDedekindDomain NumberField
open NumberField.QuadraticField (isFundamentalDiscr_discr)
namespace TauCeti.ClassFieldTheory
open GlobalNumberFields Algebra.IsQuadraticExtension Multiquadratic Rat.HeightOneSpectrum
variable (L : Type*) [Field L] [CharZero L] [Algebra.IsQuadraticExtension ℚ L]
  (v : HeightOneSpectrum (𝓞 ℚ))
/-- At an unramified rational prime the prime idele has value `χ_D(p)`. -/
theorem coe_quadraticIdeleClassCharacter_primeIdeleClass_eq_fundamentalDiscriminantChar
    (hv : ¬ (Ideal.absNorm v.asIdeal : ℤ) ∣ discr L) :
    (quadraticIdeleClassCharacter ℚ L (primeIdeleClass ℚ v) : ℤ) =
      fundamentalDiscriminantChar (discr L) (isFundamentalDiscr_discr L)
        (Ideal.absNorm v.asIdeal) := by
  let p := Ideal.absNorm v.asIdeal
  have hp : Fact p.Prime := ⟨prime_absNorm_asIdeal v⟩
  obtain ⟨Q, hQ, hQv⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 L)))
  have hQp := liesOver_span_absNorm v Q
  have := Chebotarev.isUnramifiedAt_of_absNorm_not_dvd_discr L v hv Q
  have hc := Ideal.ncard_primesOver_mul_inertiaDeg_eq_finrank_of_isUnramifiedAt
    (p := Ideal.span {(p : ℤ)}) Q
  rw [finrank_eq_two, ← Ideal.inertiaDeg_ringOfIntegers_rat_eq_int] at hc
  rcases Int.units_eq_one_or (quadraticIdeleClassCharacter ℚ L (primeIdeleClass ℚ v)) with h | h
  · rw [h, Units.val_one]
    rw [(quadraticIdeleClassCharacter_primeIdeleClass_eq_one_iff_inertiaDeg_eq_one
      L v Q).mp h, mul_one] at hc
    exact ((fundamentalDiscriminantChar_discr_eq_one_iff (finrank_eq_two ℚ L) p).mpr hc).symm
  · rw [h, Units.coe_neg_one]
    rw [(quadraticIdeleClassCharacter_primeIdeleClass_eq_neg_one_iff_inertiaDeg_eq_two
      L v Q).mp h] at hc
    exact ((fundamentalDiscriminantChar_discr_eq_neg_one_iff (finrank_eq_two ℚ L) p).mpr
      ⟨mt (NumberField.mem_ramifiedPrimes_iff_dvd_discr hp.out).mp hv, by omega⟩).symm
/-- At a rational prime not dividing the discriminant, every uniformizer has sign χ_D(p). -/
theorem finiteNormCharacter_eq_fundamentalDiscriminantChar_of_absNorm_not_dvd_discr_of_isUniformizer
    (hv : ¬ (Ideal.absNorm v.asIdeal : ℤ) ∣ discr L)
    {π : (v.adicCompletion ℚ)ˣ} (hπ : IsUniformizer (v.adicCompletion ℚ) π) :
    (finiteNormCharacter ℚ L v π : ℤ) =
      fundamentalDiscriminantChar (discr L) (isFundamentalDiscr_discr L)
        (Ideal.absNorm v.asIdeal) := by
  rw [finiteNormCharacter_eq_quadraticIdeleClassCharacter_primeIdeleClass_of_isUniformizer
    L v (mt (Chebotarev.mem_ramifiedPrimes_rat_iff_dvd_discr L v).mp hv) hπ,
    coe_quadraticIdeleClassCharacter_primeIdeleClass_eq_fundamentalDiscriminantChar L v hv]
/-- When the discriminant is five modulo eight, two has negative sign at the dyadic place. -/
theorem finiteNormCharacter_two_eq_neg_one_of_discr_mod_eight_eq_five_of_absNorm_eq_two
    (hD : discr L % 8 = 5) (hv : Ideal.absNorm v.asIdeal = 2) :
    finiteNormCharacter ℚ L v (Units.mk0 2 two_ne_zero) = -1 := by
  have hu : IsUniformizer (v.adicCompletion ℚ) (Units.mk0 2 two_ne_zero) := by
    rw [HeightOneSpectrum.isUniformizer_iff_valued_eq_exp_neg_one, Units.val_mk0]
    simpa only [Nat.cast_ofNat, hv, ite_true] using
      valued_adicCompletion_natCast_of_prime v Nat.prime_two
  rw [← Units.val_eq_neg_one,
    finiteNormCharacter_eq_fundamentalDiscriminantChar_of_absNorm_not_dvd_discr_of_isUniformizer
      L v (by rw [hv]; omega) hu, hv, Nat.cast_ofNat]
  exact (fundamentalDiscriminantChar_two_eq_neg_one_iff _).mpr hD
/-- At an unramified rational place every other rational prime has positive sign. -/
theorem finiteNormCharacter_natCast_eq_one_of_prime_of_absNorm_ne_of_absNorm_not_dvd_discr
    (p : ℕ) (hp : p.Prime) (hne : Ideal.absNorm v.asIdeal ≠ p)
    (hv : ¬ (Ideal.absNorm v.asIdeal : ℤ) ∣ discr L) :
    finiteNormCharacter ℚ L v (Units.mk0 (p : v.adicCompletion ℚ) (by exact_mod_cast hp.ne_zero)) =
      1 := by
  apply finiteNormCharacter_eq_one_of_notMem_ramifiedPrimes_of_mem_unitFiltration_zero
    _ _ _ (mt (Chebotarev.mem_ramifiedPrimes_rat_iff_dvd_discr L v).mp hv)
  rw [HeightOneSpectrum.mem_unitFiltration_zero_adicCompletion_iff, Units.val_mk0,
    valued_adicCompletion_natCast_of_prime v hp, ite_eq_right hne]
/-- Away from the prime of a prime discriminant, the absolute norm does not divide it. -/
theorem absNorm_not_dvd_of_isPrimeDiscriminant_of_ne_primeDiscriminantPrime
    {D : ℤ} (hD : IsPrimeDiscriminant D) (hv : Ideal.absNorm v.asIdeal ≠ primeDiscriminantPrime D) :
    ¬ (Ideal.absNorm v.asIdeal : ℤ) ∣ D :=
  (natCast_dvd_primeDiscriminant_iff hD (prime_absNorm_asIdeal v)).not.mpr hv
/-- Away from the unique prime dividing a prime discriminant, minus one has positive sign. -/
theorem finiteNormCharacter_neg_one_of_isPrimeDiscriminant_of_absNorm_ne
    (hD : IsPrimeDiscriminant (discr L))
    (hv : Ideal.absNorm v.asIdeal ≠ primeDiscriminantPrime (discr L)) :
    finiteNormCharacter ℚ L v (-1) = 1 :=
  finiteNormCharacter_neg_one_of_notMem_ramifiedPrimes ℚ L v
    ((Chebotarev.mem_ramifiedPrimes_rat_iff_dvd_discr L v).not.mpr
      (absNorm_not_dvd_of_isPrimeDiscriminant_of_ne_primeDiscriminantPrime v hD hv))
/-- For negative discriminant the real character sends minus one to minus one. -/
theorem infiniteNormCharacter_neg_one_of_discr_neg (h : discr L < 0) (w : InfinitePlace ℚ) :
    infiniteNormCharacter ℚ L w (-1) = -1 := by
  have := IsTotallyComplex.of_discr_lt_zero h (finrank_eq_two ℚ L)
  exact infiniteNormCharacter_neg_one_of_isTotallyComplex ℚ L w (IsTotallyReal.isReal w)
/-- For negative prime discriminant the unique ramified finite place has sign −1 at −1. -/
theorem finiteNormCharacter_neg_one_of_isPrimeDiscriminant_of_discr_neg_of_absNorm_eq
    (hD : IsPrimeDiscriminant (discr L)) (hn : discr L < 0)
    (hv : Ideal.absNorm v.asIdeal = primeDiscriminantPrime (discr L)) :
    finiteNormCharacter ℚ L v (-1) = -1 := by
  have h := finprod_finiteNormCharacter_neg_one_mul_prod_infiniteNormCharacter_neg_one_eq_one ℚ L
  rw [Fintype.prod_unique, infiniteNormCharacter_neg_one_of_discr_neg L hn,
    finprod_eq_single _ v, mul_neg_one, neg_eq_iff_eq_neg] at h
  · exact h
  exact fun u hu ↦ finiteNormCharacter_neg_one_of_isPrimeDiscriminant_of_absNorm_ne L u hD fun he ↦
    hu (absNorm_asIdeal_injective (he.trans hv.symm))
end TauCeti.ClassFieldTheory
