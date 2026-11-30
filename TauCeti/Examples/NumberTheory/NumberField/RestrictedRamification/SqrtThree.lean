/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.Tactic.NormNum.IsSquare
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers

/-!
# Check: a square root of `3` does not lie in `ℚ_S` for `S` the places above `2`

Let `S` be the set of finite places of `ℚ` above `2` and `Ω` any field extension of `ℚ`. A root
`x` of `X² - 3` in `Ω` does not lie in the maximal extension `ℚ_S` unramified outside `S`: the
field `ℚ(x) ≅ ℚ(√3)` has discriminant `12`, so `3` ramifies in it
(`NumberField.not_dvd_discr_iff_isUnramifiedIn`), and `3 ∉ S`. This is the counterpart of the
roots `i`, `√2` that do lie in `ℚ_S` (`Examples/NumberTheory/NumberField/RestrictedRamification/
Roots.lean`).
-/

public section

open IntermediateField IsDedekindDomain Polynomial

open scoped NumberField

namespace TauCeti.Examples.RestrictedRamification

open TauCeti.RestrictedRamification

variable {Ω : Type*} [Field Ω] [Algebra ℚ Ω] {x : Ω}

/-- A square root of `3` has minimal polynomial `X² - 3` over `ℚ`. -/
theorem minpoly_eq_of_sq_eq_three (hx : x ^ 2 = 3) : minpoly ℚ x = X ^ 2 - C 3 :=
  (minpoly.eq_of_irreducible_of_monic
    (irreducible_X_pow_sub_C_of_prime Nat.prime_two fun b hb ↦
      (by norm_num : ¬ IsSquare (3 : ℚ)) ⟨b, by rw [← hb, sq]⟩)
    (by simp [hx]) (monic_X_pow_sub_C _ two_ne_zero)).symm

/-- **The discriminant of `ℚ(√3)` is `12`** (`3` is squarefree and `3 ≢ 1 (mod 4)`). -/
theorem discr_adjoin_eq_of_sq_eq_three (hx : x ^ 2 = 3) [NumberField ℚ⟮x⟯] :
    NumberField.discr ℚ⟮x⟯ = 12 := by
  have hint : IsIntegral ℚ x := ⟨_, monic_X_pow_sub_C (3 : ℚ) two_ne_zero, by simp [hx]⟩
  have hfr := adjoin.finrank hint
  rw [minpoly_eq_of_sq_eq_three hx, natDegree_X_pow_sub_C] at hfr
  have : Algebra.IsQuadraticExtension ℚ ℚ⟮x⟯ := ⟨by convert hfr; exact Subsingleton.elim _ _⟩
  have hz : (AdjoinSimple.gen ℚ x) ^ 2 = ((3 : ℤ) : ℚ⟮x⟯) := by
    apply Subtype.ext
    simp only [AdjoinSimple.coe_gen, SubmonoidClass.coe_pow, hx]
    norm_cast
  have hzQ : AdjoinSimple.gen ℚ x ∉ Set.range (algebraMap ℚ ℚ⟮x⟯) := by
    rintro ⟨q, hq⟩
    apply (by norm_num : ¬ IsSquare (3 : ℚ))
    refine ⟨q, (algebraMap ℚ Ω).injective ?_⟩
    have h' : algebraMap ℚ Ω q = x := by simpa using congrArg Subtype.val hq
    rw [map_mul, h', ← sq, hx, map_ofNat]
  obtain ⟨θ, hmin, hgen⟩ := NumberField.exists_gen_of_sq_eq_intCast hz hzQ
  rw [NumberField.discr_eq_four_mul_of_mod_four_ne_one hmin hgen Int.prime_three.squarefree
    (by decide)]
  norm_num

/-- **A root of `X² - 3` does not lie in `ℚ_S`, `S` the places above `2`**: `3` ramifies in
`ℚ(√3)`, since it divides the discriminant `12`, and the place `3` is not in `S`. -/
theorem notMem_maxUnramifiedOutside_two_of_sq_eq_three (hx : x ^ 2 = 3) :
    x ∉ maxUnramifiedOutside ℚ Ω {v | (2 : 𝓞 ℚ) ∈ v.asIdeal} := by
  intro h
  have hint : IsIntegral ℚ x := ⟨_, monic_X_pow_sub_C (3 : ℚ) two_ne_zero, by simp [hx]⟩
  have hfin := adjoin.finiteDimensional hint
  have hur := le_maxUnramifiedOutside_iff.1 (adjoin_simple_le_iff.2 h)
  have : NumberField ℚ⟮x⟯ :=
    { to_finiteDimensional := by convert hfin; exact Subsingleton.elim _ _ }
  -- Use the intermediate-field algebra, in which `K_S` is stated, for the algebra `𝓞 ℚ → 𝓞 ℚ(x)`.
  let : Algebra ℚ ℚ⟮x⟯ := ℚ⟮x⟯.algebra'
  -- `3` divides the discriminant `12`, so it ramifies over `ℤ`.
  have hram : ¬ Algebra.IsUnramifiedIn (𝓞 ℚ⟮x⟯) (Ideal.span {(3 : ℤ)}) := by
    rw [← NumberField.not_dvd_discr_iff_isUnramifiedIn ℚ⟮x⟯ (𝓞 ℚ⟮x⟯) Int.prime_three, not_not,
      discr_adjoin_eq_of_sq_eq_three hx]
    norm_num
  refine hram fun P hP hPl ↦ ?_
  -- The prime of `𝓞 ℚ` below `P` contains `3`, so not `2`.
  have h3 : (3 : 𝓞 ℚ) ∈ P.comap (algebraMap (𝓞 ℚ) (𝓞 ℚ⟮x⟯)) := by
    rw [Ideal.mem_comap, map_ofNat]
    have := (Ideal.mem_of_liesOver P (Ideal.span {(3 : ℤ)}) 3).1 (Ideal.mem_span_singleton_self 3)
    simpa using this
  let v : HeightOneSpectrum (𝓞 ℚ) :=
    ⟨P.comap (algebraMap (𝓞 ℚ) (𝓞 ℚ⟮x⟯)), Ideal.comap_isPrime _ _, fun h0 ↦ by
      rw [h0, Ideal.mem_bot] at h3
      exact absurd (congrArg ((↑) : 𝓞 ℚ → ℚ) h3) (by norm_num)⟩
  have hv : v ∉ {v : HeightOneSpectrum (𝓞 ℚ) | (2 : 𝓞 ℚ) ∈ v.asIdeal} := fun h2 ↦
    v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by
      have := v.asIdeal.sub_mem h3 (h2 : (2 : 𝓞 ℚ) ∈ v.asIdeal)
      norm_num at this
      exact this))
  have := hur v hv P hP ⟨rfl⟩
  exact Algebra.FormallyUnramified.comp ℤ (𝓞 ℚ) (Localization.AtPrime P)

end TauCeti.Examples.RestrictedRamification
