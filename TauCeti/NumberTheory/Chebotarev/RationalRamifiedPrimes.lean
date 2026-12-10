/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebotarev.RamifiedPrimes
public import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
public import TauCeti.NumberTheory.NumberField.RamifiedPrimes

/-!
# Ramified primes of a number field over `ℚ`, as places and as rational primes

A number field `L` has two descriptions of the primes of `ℚ` that ramify in it. The Chebotarev
API records them as height-one primes of `𝓞 ℚ`, `NumberField.Chebotarev.ramifiedPrimes ℚ L`, with
unramifiedness over the base ring `𝓞 ℚ`. The quadratic and multiquadratic API records them as
natural numbers, `NumberField.ramifiedPrimes L`, with unramifiedness over `ℤ`. The two agree under
the bijection `v ↦ N(v)` between the places of `ℚ` and the rational primes, because `ℤ → 𝓞 ℚ` is
an isomorphism, so ramification indices over `ℤ` and over `𝓞 ℚ` coincide
(`Ideal.ramificationIdx_ringOfIntegers_rat_eq_int`).

## Main results

* `Ideal.isUnramifiedAt_ringOfIntegers_rat_iff`: a prime of `𝓞 L` is unramified over `𝓞 ℚ`
  exactly when it is unramified over `ℤ`.
* `NumberField.Chebotarev.mem_ramifiedPrimes_rat_iff`: a place `v` of `ℚ` ramifies in `L` exactly
  when its rational prime `N(v)` does.
-/

public section

open IsDedekindDomain
open scoped NumberField

variable {L : Type*} [Field L] [NumberField L]

namespace Ideal

/-- **Unramifiedness over `𝓞 ℚ` is unramifiedness over `ℤ`.** A prime of `𝓞 L` is unramified over
`𝓞 ℚ` exactly when it is unramified over `ℤ`: both mean ramification index one, and the two
ramification indices agree. -/
theorem isUnramifiedAt_ringOfIntegers_rat_iff (P : Ideal (𝓞 L)) [P.IsPrime] :
    Algebra.IsUnramifiedAt (𝓞 ℚ) P ↔ Algebra.IsUnramifiedAt ℤ P := by
  rw [← Ideal.ramificationIdx_eq_one_iff, ← Ideal.ramificationIdx_eq_one_iff,
    ramificationIdx_ringOfIntegers_rat_eq_int]

end Ideal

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

end NumberField.Chebotarev
