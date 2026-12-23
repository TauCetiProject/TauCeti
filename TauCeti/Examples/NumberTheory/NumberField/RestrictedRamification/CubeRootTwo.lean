/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Basic
import Mathlib.NumberTheory.RamificationInertia.Unramified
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
  `3 ∈ P³ ≤ P²` (`three_mem_pow_three_of_pow_three_eq_two`); hence `e(P | 3) ≥ 2`.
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

/-- **`3` lies in the cube of every prime of `ℚ(∛2)` above it.** If a number field `L` contains
`y` with `y³ = 2`, then every prime `P` of `𝓞 L` containing `3` satisfies `3 ∈ P³`. -/
theorem three_mem_pow_three_of_pow_three_eq_two {L : Type*} [Field L] {y : L}
    (hy : y ^ 3 = 2) {P : Ideal (𝓞 L)} (hP : P.IsPrime) (h3P : (3 : 𝓞 L) ∈ P) :
    (3 : 𝓞 L) ∈ P ^ 3 := by
  have h2 : IsIntegral ℤ (2 : L) := by simpa using isIntegral_algebraMap (R := ℤ) (A := L) (x := 2)
  let z : 𝓞 L := ⟨y, IsIntegral.of_pow three_pos (hy ▸ h2)⟩
  have hz : z ^ 3 = 2 := NumberField.RingOfIntegers.ext <| by push_cast [z]; exact hy
  -- `3 = (y + 1)³ (y - 1)` in `𝓞 L` with `y - 1` a unit, so `P` contains `y + 1`.
  have h3 : (3 : 𝓞 L) = (z + 1) ^ 3 * (z - 1) := by linear_combination (-(z + 2)) * hz
  have hunit : IsUnit (z - 1) :=
    isUnit_iff_exists_inv.2 ⟨z ^ 2 + z + 1, by linear_combination hz⟩
  rw [h3] at h3P ⊢
  refine Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ?_ 3)
  rcases hP.mem_or_mem h3P with h | h
  · exact hP.mem_of_pow_mem 3 h
  · exact absurd (P.eq_top_of_isUnit_mem h hunit) hP.ne_top

/-- **`3` ramifies in `ℚ(∛2)`.** If a number field `L` contains `y` with `y³ = 2`, then `(3)` is
not unramified in `𝓞 L`. -/
theorem not_isUnramifiedIn_three_of_pow_three_eq_two {L : Type*} [Field L] [NumberField L]
    {y : L} (hy : y ^ 3 = 2) : ¬ Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(3 : ℤ)}) := by
  intro hun
  -- a maximal ideal `P` of `𝓞 L` above `3`
  have hmax : (Ideal.span {(3 : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by norm_num)).2 Int.prime_three).isMaximal (by simp)
  obtain ⟨P, hP, hPl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L)
    (Ideal.span {(3 : ℤ)})
  have h3P : (3 : 𝓞 L) ∈ P := by
    have : (3 : ℤ) ∈ P.under ℤ := hPl.over ▸ Ideal.mem_span_singleton_self 3
    simpa using this
  -- so `3 ∈ P³ ≤ P²`, and `e(P | 3) ≠ 1`
  have hle : (Ideal.span {(3 : ℤ)}).map (algebraMap ℤ (𝓞 L)) ≤ P ^ 2 := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem, map_ofNat]
    exact Ideal.pow_le_pow_right (by norm_num)
      (three_mem_pow_three_of_pow_three_eq_two hy hP.isPrime h3P)
  have h0 : (Ideal.span {(3 : ℤ)}).map (algebraMap ℤ (𝓞 L)) ≠ ⊥ := by
    rw [Ideal.map_span, Set.image_singleton, map_ofNat, ne_eq, Ideal.span_singleton_eq_bot]
    exact_mod_cast (three_ne_zero : (3 : L) ≠ 0)
  have h1 := hun.ramificationIdx_eq_one hPl
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ P h0] at h1
  have hfin : FiniteMultiplicity P ((Ideal.span {(3 : ℤ)}).map (algebraMap ℤ (𝓞 L))) := by
    exact .of_prime_left (Ideal.prime_of_isPrime (ne_bot_of_le_ne_bot h0 (hle.trans
      (Ideal.pow_le_self two_ne_zero))) hP.isPrime) h0
  exact hfin.not_pow_dvd_of_multiplicity_lt (m := 2) (by omega) (Ideal.dvd_iff_le.2 hle)

/-- **The prime `3` cannot be omitted**: a root of `X³ - 2` does not lie in `ℚ_S` for `S` the
places above `2`, since `3` ramifies in `ℚ(x)`. -/
theorem notMem_maxUnramifiedOutside_two_of_pow_three_eq_two (hx : x ^ 3 = 2) :
    x ∉ maxUnramifiedOutside ℚ Ω {v | (2 : 𝓞 ℚ) ∈ v.asIdeal} := by
  refine notMem_maxUnramifiedOutside_of_not_isUnramifiedIn Nat.prime_three
    (fun v h2 h3 ↦ v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)) ?_
  · convert sub_mem h3 h2 using 1
    norm_num
  have h2 : IsIntegral ℚ (2 : Ω) := by simpa using isIntegral_algebraMap (R := ℚ) (A := Ω) (x := 2)
  have := adjoin.finiteDimensional (IsIntegral.of_pow three_pos (hx ▸ h2))
  let : Algebra ℚ ℚ⟮x⟯ := ℚ⟮x⟯.algebra'
  have : NumberField ℚ⟮x⟯ := NumberField.of_module_finite ℚ ℚ⟮x⟯
  exact not_isUnramifiedIn_three_of_pow_three_eq_two (y := AdjoinSimple.gen ℚ x)
    (Subtype.ext <| by rw [SubmonoidClass.coe_pow, AdjoinSimple.coe_gen, hx]; norm_cast)

end TauCeti.Examples.RestrictedRamification
