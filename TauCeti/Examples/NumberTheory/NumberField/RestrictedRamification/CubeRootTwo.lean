/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Basic
import Mathlib.NumberTheory.RamificationInertia.Unramified
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.RestrictedRamification.Roots

/-!
# Check: a cube root of `2` lies in `ℚ_S` for `S = {2, 3}`, and `3` cannot be omitted

Let `Ω` be any field extension of `ℚ` and `x ∈ Ω` a root of `X³ - 2`. This is the root of an
`S`-unit check for restricted ramification with `u = 2`, `n = 3` and `S` the places above `2`.

* `x` lies in the maximal extension `ℚ_S` unramified outside the places above `2` and `3`
  (`TauCeti.RestrictedRamification.mem_maxUnramifiedOutside_of_pow_eq`): the new prime `3` is the
  exponent `n`.
* `x` does not lie in the maximal extension unramified outside the places above `2`: the prime `3`
  ramifies in `ℚ(x)`. In the ring of integers of `ℚ(x)` one has `3 = (x + 1)³ (x - 1)` and
  `x - 1` is a unit with inverse `x² + x + 1`, so every prime `P` above `3` contains `x + 1` and
  `3 ∈ P²`; hence `e(P | 3) ≥ 2`.
-/

public section

open IntermediateField IsDedekindDomain

open scoped NumberField

namespace TauCeti.Examples.RestrictedRamification

open TauCeti.RestrictedRamification

variable {Ω : Type*} [Field Ω] [Algebra ℚ Ω] {x : Ω}

/-- **A root of `X³ - 2` lies in `ℚ_S`, `S` the places above `2` and `3`**: it is a cube root of
the `S`-unit `2`, and the places dividing the exponent `3` are in `S`. -/
theorem mem_maxUnramifiedOutside_two_three_of_pow_three_eq_two (hx : x ^ 3 = 2) :
    x ∈ maxUnramifiedOutside ℚ Ω {v | (2 : 𝓞 ℚ) ∈ v.asIdeal ∨ (3 : 𝓞 ℚ) ∈ v.asIdeal} := by
  refine mem_maxUnramifiedOutside_of_pow_eq (a := algebraMap (𝓞 ℚ) ℚ 2) (n := 3) ?_
    three_ne_zero fun v hv ↦ ⟨?_, ?_⟩
  · rw [map_ofNat, map_ofNat, hx]
  · exact fun h ↦ hv (Or.inr (by exact_mod_cast h))
  · exact (HeightOneSpectrum.valuation_eq_one_iff_notMem v).2 fun h ↦ hv (Or.inl h)

/-- **`3` ramifies in `ℚ(∛2)`.** If `x³ = 2` in a field extension `L` of `ℚ`, then `3` is
ramified in the ring of integers of `L`: `3 = (x + 1)³ (x - 1)` there, with `x - 1` a unit, so
every prime above `3` contains `x + 1` and has ramification index at least `2`. -/
theorem not_isUnramifiedIn_three_of_pow_three_eq_two {L : Type*} [Field L] [NumberField L]
    {y : L} (hy : y ^ 3 = 2) : ¬ Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(3 : ℤ)}) := by
  intro hun
  -- `y` as an integer of `L`
  have h2 : IsIntegral ℤ (2 : L) := by simpa using isIntegral_algebraMap (R := ℤ) (A := L) (x := 2)
  have hint : IsIntegral ℤ y := IsIntegral.of_pow three_pos (hy ▸ h2)
  let z : 𝓞 L := ⟨y, hint⟩
  have hz : z ^ 3 = 2 := NumberField.RingOfIntegers.ext <| by push_cast [z]; exact hy
  have h3 : (3 : 𝓞 L) = (z + 1) ^ 2 * ((z + 1) * (z - 1)) := by linear_combination (-(z + 2)) * hz
  have hunit : IsUnit (z - 1) :=
    isUnit_iff_exists_inv.2 ⟨z ^ 2 + z + 1, by linear_combination hz⟩
  -- a maximal ideal `P` of `𝓞 L` above `3`
  have hmax : (Ideal.span {(3 : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by norm_num)).2 Int.prime_three).isMaximal (by simp)
  obtain ⟨P, hP, hPl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L)
    (Ideal.span {(3 : ℤ)})
  have h3P : (3 : 𝓞 L) ∈ P := by
    have : (3 : ℤ) ∈ P.under ℤ := hPl.over ▸ Ideal.mem_span_singleton_self 3
    simpa using this
  -- `x + 1 ∈ P`, since `x - 1` is a unit
  have hz1 : z + 1 ∈ P := by
    rw [h3] at h3P
    rcases hP.isPrime.mem_or_mem h3P with h | h
    · exact hP.isPrime.mem_of_pow_mem 2 h
    · rcases hP.isPrime.mem_or_mem h with h | h
      · exact h
      · exact absurd (P.eq_top_of_isUnit_mem h hunit) hP.ne_top
  -- so `3 ∈ P²`, and `e(P | 3) ≠ 1`
  have hle : (Ideal.span {(3 : ℤ)}).map (algebraMap ℤ (𝓞 L)) ≤ P ^ 2 := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem, map_ofNat, h3]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hz1 2)
  have hne := (Ideal.ramificationIdx'_ne_one_iff (hle.trans (Ideal.pow_le_self two_ne_zero))).2 hle
  rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ (by simp)] at hne
  exact hne (hun.ramificationIdx_eq_one hPl)

/-- **The prime `3` cannot be omitted**: a root of `X³ - 2` does not lie in `ℚ_S` for `S` the
places above `2`, since `3` ramifies in `ℚ(x)`. -/
theorem notMem_maxUnramifiedOutside_two_of_pow_three_eq_two (hx : x ^ 3 = 2) :
    x ∉ maxUnramifiedOutside ℚ Ω {v | (2 : 𝓞 ℚ) ∈ v.asIdeal} := by
  -- The `ℚ`-algebra structure on `Ω` is unique; use the canonical one of a characteristic-zero
  -- field.
  have := algebraRat.charZero Ω
  obtain rfl : ‹Algebra ℚ Ω› = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  intro h
  have h2 : IsIntegral ℚ (2 : Ω) := by simpa using isIntegral_algebraMap (R := ℚ) (A := Ω) (x := 2)
  have hint : IsIntegral ℚ x := IsIntegral.of_pow three_pos (hx ▸ h2)
  have hfin := adjoin.finiteDimensional hint
  have : NumberField ℚ⟮x⟯ := { to_finiteDimensional := hfin }
  have hur := le_maxUnramifiedOutside_iff.1 (adjoin_simple_le_iff.2 h)
  -- Use the intermediate-field algebra, in which `K_S` is stated, for the algebra `𝓞 ℚ → 𝓞 ℚ(x)`.
  let : Algebra ℚ ℚ⟮x⟯ := ℚ⟮x⟯.algebra'
  have hram := not_isUnramifiedIn_three_of_pow_three_eq_two (L := ℚ⟮x⟯)
    (y := AdjoinSimple.gen ℚ x)
    (Subtype.ext <| by rw [SubmonoidClass.coe_pow, AdjoinSimple.coe_gen, hx]; norm_cast)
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
