/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.ComplexConjugation.ConjugatePlace

/-!
# Tests of conjugate and self-conjugate places

* `ℚ`: every prime is self-conjugate.
* `ℚ(i)`, here any `4`-th cyclotomic extension of `ℚ`: the place above `3` is self-conjugate, and
  neither place above `5` is, so conjugacy of places is not reflexive.
* `ℚ(2^(1/3))`, here any cubic field: any two finite places are conjugate.
-/

public section

open NumberField IsDedekindDomain HeightOneSpectrum

namespace TauCeti.Examples.ConjugatePlace

/-- `ℚ`: every prime is self-conjugate. -/
example (v : HeightOneSpectrum (𝓞 ℚ)) : IsSelfConjugate v := by simp

section GaussianRationals

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

/-- `ℚ(i)`: the place above `3` is self-conjugate, since it is friendly. -/
theorem isSelfConjugate_of_liesOver_three (v : HeightOneSpectrum (𝓞 K))
    [v.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})] : IsSelfConjugate v :=
  ((isFriendly_iff_mod_four_eq_three v 3).mpr rfl).isSelfConjugate

/-- `ℚ(i)`: neither place above `5` is self-conjugate. It is unramified over `ℚ` and not
friendly. -/
theorem not_isSelfConjugate_of_liesOver_five (v : HeightOneSpectrum (𝓞 K))
    [v.asIdeal.LiesOver (Ideal.span {(5 : ℤ)})] : ¬IsSelfConjugate v := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have he : v.asIdeal.ramificationIdx ℤ = 1 :=
    IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd (m := 4) 5 K v.asIdeal (by decide)
  intro h
  exact absurd ((isFriendly_iff_mod_four_eq_three v 5).mp
    ((isFriendly_iff_ramificationIdx_eq_one_and_isSelfConjugate v).mpr ⟨he, h⟩)) (by decide)

end GaussianRationals

/-- `ℚ(2^(1/3))`, here any cubic field: any two finite places are conjugate. -/
theorem isConjugate_of_finrank_eq_three {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 3) (v v' : HeightOneSpectrum (𝓞 K)) : IsConjugate v v' :=
  isConjugate_of_odd_finrank (hK ▸ by decide) v v'

end TauCeti.Examples.ConjugatePlace
