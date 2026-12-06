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
  neither place above `5` is, so conjugacy of places is not reflexive; the two places above `5`
  are conjugate to each other.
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

/-- `ℚ(i)`: the two places above `5` are conjugate. The Galois group `Gal(ℚ(i)/ℚ)` has order `2`
and acts transitively on the places above `5`, so complex conjugation exchanges them. -/
theorem isConjugate_of_liesOver_five (v v' : HeightOneSpectrum (𝓞 K))
    [v.asIdeal.LiesOver (Ideal.span {(5 : ℤ)})] [v'.asIdeal.LiesOver (Ideal.span {(5 : ℤ)})]
    (h : v ≠ v') : IsConjugate v v' := by
  have : IsCMField K := IsCyclotomicExtension.Rat.isCMField K (S := {4}) ⟨4, rfl, by norm_num⟩
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {4} ℚ K
  rw [isConjugate_iff_complexConj_smul_eq_of_isCMField]
  obtain ⟨σ, hσ⟩ :=
    Ideal.exists_smul_eq_of_isGaloisGroup (Ideal.span {(5 : ℤ)}) v.asIdeal v'.asIdeal Gal(K/ℚ)
  have hcard : Nat.card Gal(K/ℚ) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, IsCyclotomicExtension.Rat.finrank 4 K]
    decide
  -- `σ` and complex conjugation are both nontrivial in a group of order `2`, so they agree.
  have hσ1 : σ ≠ 1 := by
    rintro rfl
    exact h (HeightOneSpectrum.ext (by simpa using hσ))
  have hc1 : (IsCMField.complexConj K).restrictScalars ℚ ≠ 1 := fun hc ↦
    IsCMField.complexConj_ne_one K (AlgEquiv.ext fun x ↦ DFunLike.congr_fun hc x)
  obtain ⟨τ, -, hτ⟩ := (Nat.card_eq_two_iff' (1 : Gal(K/ℚ))).mp hcard
  rw [← hσ, hτ σ hσ1, ← hτ _ hc1, AlgEquiv.restrictScalars_smul_ideal]

end GaussianRationals

/-- `ℚ(2^(1/3))`, here any cubic field: any two finite places are conjugate. -/
theorem isConjugate_of_finrank_eq_three {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 3) (v v' : HeightOneSpectrum (𝓞 K)) : IsConjugate v v' :=
  isConjugate_of_odd_finrank (hK ▸ by decide) v v'

end TauCeti.Examples.ConjugatePlace
