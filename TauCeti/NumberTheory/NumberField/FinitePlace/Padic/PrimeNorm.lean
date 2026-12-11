/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AdicCompletion
import TauCeti.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Completions at unramified primes of prime norm

An unramified finite place of prime absolute norm has local degree one over the rational
completion. The degree-one comparison identifies its completion with the corresponding
field of p-adic numbers as a topological rational algebra.
-/

public section

open NumberField
open scoped AdicCompletionExtension

namespace IsDedekindDomain.HeightOneSpectrum

variable {K : Type*} [Field K] [NumberField K]

/-- If a finite place has prime absolute norm and ramification index one over the corresponding
rational prime, its completion is isomorphic to the p-adic field for that prime. The isomorphism
is the inverse of the canonical embedding of the rational completion, transported along the
p-adic comparison. -/
noncomputable def adicCompletionEquivPadicOfPrimeAbsNorm (v : HeightOneSpectrum (𝓞 K))
    [Fact v.asIdeal.absNorm.Prime] (he : v.asIdeal.ramificationIdx ℤ = 1) :
    v.adicCompletion K ≃A[ℚ] ℚ_[v.asIdeal.absNorm] := by
  have hp : v.asIdeal.absNorm.Prime := Fact.out
  have hlies := Ideal.liesOver_span_absNorm_of_prime hp
  have : v.asIdeal.LiesOver
      ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm ⟨v.asIdeal.absNorm, hp⟩).asIdeal :=
    (Rat.HeightOneSpectrum.asIdeal_primesEquiv_symm (R := ℤ) ⟨v.asIdeal.absNorm, hp⟩).symm ▸ hlies
  refine adicCompletionEquivPadic v v.asIdeal.absNorm ?_
  rw [finrank_adicCompletion, he, Ideal.inertiaDeg_int_eq_one_of_prime_absNorm hp, one_mul]

end IsDedekindDomain.HeightOneSpectrum
