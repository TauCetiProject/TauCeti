/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebotarev.RamifiedPrimes
public import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm

/-!
# Ramified primes of a number field over `ℚ`, as places and as rational primes

A number field `L` has two descriptions of the primes of `ℚ` that ramify in it. The Chebotarev
API records them as height-one primes of `𝓞 ℚ`, `NumberField.Chebotarev.ramifiedPrimes ℚ L`, with
unramifiedness over the base ring `𝓞 ℚ`. The quadratic and multiquadratic API records them as
natural numbers, `NumberField.ramifiedPrimes L`, with unramifiedness over `ℤ`. The two agree under
the bijection `v ↦ N(v)` between the places of `ℚ` and the rational primes, because `ℤ → 𝓞 ℚ` is
an isomorphism, so unramifiedness over `ℤ` and over `𝓞 ℚ` coincide
(`Ideal.isUnramifiedAt_ringOfIntegers_rat_iff`).

## Main results

* `NumberField.Chebotarev.mem_ramifiedPrimes_rat_iff`: a place `v` of `ℚ` ramifies in `L` exactly
  when its rational prime `N(v)` does.
* `NumberField.Chebotarev.mem_ramifiedPrimes_rat_iff_dvd_discr`: this happens exactly when
  `N(v)` divides the discriminant of `L`.
* `NumberField.Chebotarev.isUnramifiedAt_of_absNorm_not_dvd_discr`: away from the discriminant
  every prime above the place is unramified.
-/

public section

open IsDedekindDomain
open scoped NumberField

variable {L : Type*} [Field L] [NumberField L]

namespace NumberField.Chebotarev

/-- **Ramified places of `ℚ` and ramified rational primes.** A place `v` of `ℚ` ramifies in `L`
exactly when the rational prime `N(v)` below it does. -/
theorem mem_ramifiedPrimes_rat_iff (v : HeightOneSpectrum (𝓞 ℚ)) :
    v ∈ ramifiedPrimes ℚ L ↔ Ideal.absNorm v.asIdeal ∈ NumberField.ramifiedPrimes L := by
  rw [← not_iff_not, notMem_ramifiedPrimes_iff_isUnramifiedIn, NumberField.mem_ramifiedPrimes_iff,
    not_and, not_not, imp_iff_right (Rat.HeightOneSpectrum.prime_absNorm_asIdeal v)]
  refine ⟨fun h P hP hPv ↦ ?_, fun h P hP hPv ↦ ?_⟩
  · have := Rat.HeightOneSpectrum.liesOver_of_liesOver_span_absNorm v P
    exact (Ideal.isUnramifiedAt_ringOfIntegers_rat_iff P).1 (h P hP this)
  · have := Rat.HeightOneSpectrum.liesOver_span_absNorm v P
    exact (Ideal.isUnramifiedAt_ringOfIntegers_rat_iff P).2 (h P hP this)

variable (L : Type*) [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 ℚ))

/-- A rational finite place ramifies precisely at the prime divisors of the discriminant. -/
theorem mem_ramifiedPrimes_rat_iff_dvd_discr :
    v ∈ ramifiedPrimes ℚ L ↔ (Ideal.absNorm v.asIdeal : ℤ) ∣ discr L := by
  rw [mem_ramifiedPrimes_rat_iff,
    NumberField.mem_ramifiedPrimes_iff_dvd_discr (Rat.HeightOneSpectrum.prime_absNorm_asIdeal v)]

/-- Every prime above a rational place away from the discriminant is unramified. -/
theorem isUnramifiedAt_of_absNorm_not_dvd_discr
    (hv : ¬ (Ideal.absNorm v.asIdeal : ℤ) ∣ discr L)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal] :
    Algebra.IsUnramifiedAt (𝓞 ℚ) Q := by
  have h := mt (mem_ramifiedPrimes_rat_iff_dvd_discr L v).mp hv
  rw [mem_ramifiedPrimes_iff, not_not] at h
  exact h Q

end NumberField.Chebotarev
