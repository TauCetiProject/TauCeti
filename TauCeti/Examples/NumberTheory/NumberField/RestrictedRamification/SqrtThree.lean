/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.Tactic.NormNum.IsSquare
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Check: a square root of `3` does not lie in `ℚ_S` for `S` the places above `2`

Let `S` be the set of finite places of `ℚ` above `2` and `Ω` any field extension of `ℚ`. A root
`x` of `X² - 3` in `Ω` does not lie in the maximal extension `ℚ_S` unramified outside `S`: the
field `ℚ(x) ≅ ℚ(√3)` has discriminant `12`
(`TauCeti.Multiquadratic.discr_adjoin_singleton_eq_fundamentalDiscriminant`), so `3` ramifies in it
(`NumberField.not_dvd_discr_iff_isUnramifiedIn`), and `3 ∉ S`. This is the counterpart of the
roots `i`, `√2` that do lie in `ℚ_S` (`Examples/NumberTheory/NumberField/RestrictedRamification/
Roots.lean`).
-/

public section

open IntermediateField IsDedekindDomain

open scoped NumberField

namespace TauCeti.Examples.RestrictedRamification

open TauCeti.Multiquadratic TauCeti.RestrictedRamification

variable {Ω : Type*} [Field Ω] [Algebra ℚ Ω] {x : Ω}

/-- **A root of `X² - 3` does not lie in `ℚ_S`, `S` the places above `2`**: `3` ramifies in
`ℚ(√3)`, since it divides the discriminant `12`, and the place `3` is not in `S`. -/
theorem notMem_maxUnramifiedOutside_two_of_sq_eq_three (hx : x ^ 2 = 3) :
    x ∉ maxUnramifiedOutside ℚ Ω {v | (2 : 𝓞 ℚ) ∈ v.asIdeal} := by
  -- The `ℚ`-algebra structure on `Ω` is unique; use the canonical one of a characteristic-zero
  -- field, in which the discriminant of `ℚ(x)` is computed below.
  have := algebraRat.charZero Ω
  obtain rfl : ‹Algebra ℚ Ω› = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  intro h
  have hx' : x ^ 2 = algebraMap ℤ Ω 3 := by rw [hx, map_ofNat]
  -- `ℚ(x)` has discriminant `fundamentalDiscriminant 3 = 12`.
  have hd := discr_adjoin_singleton_eq_fundamentalDiscriminant Int.prime_three.squarefree hx'
    (by norm_num)
  extract_lets hint at hd
  have hfin := adjoin.finiteDimensional hint
  have : NumberField ℚ⟮x⟯ := { to_finiteDimensional := hfin }
  have hur := le_maxUnramifiedOutside_iff.1 (adjoin_simple_le_iff.2 h)
  -- Use the intermediate-field algebra, in which `K_S` is stated, for the algebra `𝓞 ℚ → 𝓞 ℚ(x)`.
  let : Algebra ℚ ℚ⟮x⟯ := ℚ⟮x⟯.algebra'
  -- `3` divides the discriminant `12`, so it ramifies over `ℤ`.
  have hram : ¬ Algebra.IsUnramifiedIn (𝓞 ℚ⟮x⟯) (Ideal.span {(3 : ℤ)}) := by
    rw [← NumberField.not_dvd_discr_iff_isUnramifiedIn ℚ⟮x⟯ (𝓞 ℚ⟮x⟯) Int.prime_three, not_not,
      hd, fundamentalDiscriminant_of_mod_four_ne_one (by decide)]
    norm_num
  refine hram fun P hP hPl ↦ ?_
  -- `P` lies over the prime `v` of `𝓞 ℚ` above `3`, which does not contain `2`.
  obtain ⟨v, hv3⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq Nat.prime_three
  have : P.LiesOver (Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)}) := by
    rwa [hv3, Nat.cast_ofNat]
  have hv : v ∉ {v : HeightOneSpectrum (𝓞 ℚ) | (2 : 𝓞 ℚ) ∈ v.asIdeal} := fun h2 ↦ by
    have := (Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd v (n := 2)).1
      (by exact_mod_cast h2)
    norm_num [hv3] at this
  have := hur v hv P hP (Rat.HeightOneSpectrum.liesOver_of_liesOver_span_absNorm v P)
  exact Algebra.FormallyUnramified.comp ℤ (𝓞 ℚ) (Localization.AtPrime P)

end TauCeti.Examples.RestrictedRamification
