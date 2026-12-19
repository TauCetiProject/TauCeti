/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.ModEq
public import TauCeti.NumberTheory.NumberField.Index.DedekindCriterion
public import TauCeti.NumberTheory.NumberField.Index.Discriminant
import TauCeti.NumberTheory.NumberField.Minpoly
import TauCeti.RingTheory.Polynomial.Eisenstein.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Rings of integers of pure cubic fields

Let `K` be a cubic number field containing an algebraic integer `θ` with `θ³ = m`, where `m` is a
squarefree integer other than `±1`. Then `θ` generates `K`, its minimal polynomial is `X³ - m`,
and the index `[𝓞 K : ℤ[θ]]` is `3` if `m² ≡ 1 (mod 9)` and `1` otherwise. Consequently
`𝓞 K = ℤ[θ]` exactly when `m² ≢ 1 (mod 9)`, and the discriminant of `K` is `-27 m²` in that case
and `-3 m²` otherwise.

The proof applies Dedekind's criterion at the primes dividing the polynomial discriminant
`-27 m²`. At a prime `p ∣ m`, the polynomial `X³ - m` is Eisenstein, so `p` does not divide the
index. At `p = 3` with `3 ∤ m`, the reduction of `X³ - m` modulo `3` is `(X - m)³`, and
`X³ - m - (X - m)³ = 3 (m X² - m² X + (m³ - m)/3)`; the criterion fails exactly when `X - m`
divides the bracket modulo `3`, that is, when `9 ∣ m³ - m`.

For example, `𝓞 ℚ(∛2) = ℤ[∛2]` and `ℚ(∛2)` has discriminant `-108`.

## Main results

* `TauCeti.NumberField.minpoly_int_eq_X_pow_sub_C`: the minimal polynomial of an `n`-th root
  of a squarefree non-unit `m` is `Xⁿ - m`.
* `TauCeti.NumberField.adjoin_rat_eq_top_of_pow_eq`: such a root generates a field of degree `n`.
* `TauCeti.NumberField.IntegralPrimitiveElement.not_dvd_index_of_pow_eq_of_dvd`: a prime factor
  of `m` does not divide the index of an `n`-th root of `m`.
* `TauCeti.NumberField.IntegralPrimitiveElement.eq_three_of_dvd_index_of_pow_three_eq`: `3` is
  the only prime that can divide the index of a cube root.
* `TauCeti.NumberField.IntegralPrimitiveElement.three_dvd_index_iff_of_pow_three_eq`: `3` divides
  the index exactly when `m² ≡ 1 (mod 9)`.
* `TauCeti.NumberField.IntegralPrimitiveElement.index_eq_one_of_pow_three_eq` and
  `TauCeti.NumberField.IntegralPrimitiveElement.index_eq_three_of_pow_three_eq`: the index.
* `TauCeti.NumberField.adjoin_int_eq_top_iff_of_pow_three_eq`: `𝓞 K = ℤ[θ]` if and only if
  `m² ≢ 1 (mod 9)`.
* `TauCeti.NumberField.discr_eq_of_pow_three_eq_of_not_modEq` and
  `TauCeti.NumberField.discr_eq_of_pow_three_eq_of_modEq`: the discriminant of `K`.

## References

* R. Dedekind, *Über die Anzahl der Idealklassen in reinen kubischen Zahlkörpern*,
  J. Reine Angew. Math. 121 (1900), 40–123.
* H. Cohen, *A Course in Computational Algebraic Number Theory*, Theorem 6.1.4 and §6.4.
* D. A. Marcus, *Number Fields*, 2nd edition, Springer 2018, Chapter 2, Exercise 41.
-/

public section

open Polynomial
open scoped NumberField

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K] {m : ℤ} {n : ℕ}

/-- An integer that is an `n`-th power of an algebraic integer, but not a unit, forces `n ≠ 0`. -/
private theorem ne_zero_of_pow_eq {θ : 𝓞 K} (hθ : θ ^ n = m) (hu : ¬ IsUnit m) : n ≠ 0 := by
  rintro rfl
  have h1 : m = 1 := by exact_mod_cast hθ.symm.trans (pow_zero θ)
  exact hu (h1 ▸ isUnit_one)

/-- **The minimal polynomial of a radical.** If an algebraic integer `θ` is an `n`-th root of a
squarefree integer `m` that is not a unit, then its minimal polynomial over `ℤ` is `Xⁿ - m`. -/
theorem minpoly_int_eq_X_pow_sub_C {θ : 𝓞 K} (hθ : θ ^ n = m) (hm : Squarefree m)
    (hu : ¬ IsUnit m) : minpoly ℤ θ = X ^ n - C m := by
  have hn := ne_zero_of_pow_eq hθ hu
  have haeval : aeval θ (X ^ n - C m) = 0 := by simp [hθ]
  exact eq_of_monic_of_associated (minpoly.monic θ.isIntegral)
    (monic_X_pow_sub_C m hn) <| (minpoly.irreducible θ.isIntegral).associated_of_dvd
      (irreducible_X_pow_sub_C_of_squarefree hm hu hn)
      (minpoly.isIntegrallyClosed_dvd θ.isIntegral haeval)

/-- **A radical of full degree generates the field.** In a number field of degree `n`, an
algebraic integer whose `n`-th power is a squarefree non-unit integer generates the field over
`ℚ`. -/
theorem adjoin_rat_eq_top_of_pow_eq (hK : Module.finrank ℚ K = n) {θ : 𝓞 K}
    (hθ : θ ^ n = m) (hm : Squarefree m) (hu : ¬ IsUnit m) :
    Algebra.adjoin ℚ {(θ : K)} = ⊤ := by
  have hint : IsIntegral ℚ (θ : K) := .of_finite ℚ _
  have hdeg : (minpoly ℚ (θ : K)).natDegree = n := by
    rw [NumberField.RingOfIntegers.minpoly_rat_coe, minpoly_int_eq_X_pow_sub_C hθ hm hu,
      Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, natDegree_X_pow_sub_C]
  rw [← IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic hint.isAlgebraic]
  exact IntermediateField.eq_of_le_of_finrank_eq le_top
    (by rw [IntermediateField.adjoin.finrank hint, hdeg, IntermediateField.finrank_top', hK])

/-- The discriminant of `X³ - m` is `-27 m²`. -/
private theorem discr_X_pow_three_sub_C : (X ^ 3 - C m).discr = -27 * m ^ 2 := by
  rw [discr_X_pow_sub_C]
  norm_num

/-- An integer whose square is `1` modulo `9` is prime to `3`. -/
private theorem not_three_dvd_of_sq_modEq (h9 : m ^ 2 ≡ 1 [ZMOD 9]) : ¬ (3 : ℤ) ∣ m := by
  rintro ⟨j, rfl⟩
  have h := Int.ModEq.dvd h9.symm
  rw [show (3 * j) ^ 2 - 1 = 9 * j ^ 2 - 1 by ring] at h
  generalize j ^ 2 = t at h
  omega

/-- A unit of `ℤ` has square `1`, so `m² ≢ 1 (mod 9)` forces `m` not to be a unit. -/
private theorem not_isUnit_of_not_sq_modEq (h9 : ¬ m ^ 2 ≡ 1 [ZMOD 9]) : ¬ IsUnit m := by
  rintro hu
  rcases Int.isUnit_iff.mp hu with rfl | rfl <;> exact h9 rfl

namespace IntegralPrimitiveElement

/-- A cube root of a squarefree non-unit integer in a cubic field, as an integral primitive
element. -/
private def ofPowThreeEq (hK : Module.finrank ℚ K = 3) {θ : 𝓞 K} (hθ : θ ^ 3 = m)
    (hm : Squarefree m) (hu : ¬ IsUnit m) : IntegralPrimitiveElement K :=
  ⟨θ, adjoin_rat_eq_top_of_pow_eq hK hθ hm hu⟩

variable (θ : IntegralPrimitiveElement K)

/-- **A prime dividing a squarefree radicand does not divide the index.** If `θⁿ = m` with `m`
squarefree and `p` is a prime dividing `m`, then `Xⁿ - m` is Eisenstein at `p`, and `p` does not
divide `[𝓞 K : ℤ[θ]]`. -/
theorem not_dvd_index_of_pow_eq_of_dvd (hθ : θ.val ^ n = m) (hm : Squarefree m) {p : ℕ}
    [hp : Fact p.Prime] (hpm : (p : ℤ) ∣ m) : ¬ p ∣ θ.index := by
  have hpZ := Nat.prime_iff_prime_int.mp hp.out
  obtain ⟨k, rfl⟩ := hpm
  have hu : ¬ IsUnit ((p : ℤ) * k) := fun h ↦ hpZ.not_isUnit (isUnit_of_mul_isUnit_left h)
  have hn := ne_zero_of_pow_eq hθ hu
  apply θ.not_dvd_index_of_forall_eq_one_or_not_dvd_map (φ := fun _ : Unit ↦ (X : (ZMod p)[X]))
    (Φ := fun _ ↦ X) (e := fun _ ↦ n) (H := -C k) (fun _ ↦ irreducible_X) (fun _ ↦ monic_X)
    (fun _ _ _ ↦ Subsingleton.elim ..) (fun _ ↦ Nat.pos_of_ne_zero hn) (fun _ ↦ by simp)
  · rw [minpoly_int_eq_X_pow_sub_C hθ hm hu]
    simp
  · refine fun _ ↦ Or.inr fun hX ↦ ?_
    obtain ⟨j, rfl⟩ : (p : ℤ) ∣ k := by
      simpa [X_dvd_iff, ZMod.intCast_zmod_eq_zero_iff_dvd] using hX
    exact hpZ.not_isUnit (hm p ⟨j, by ring⟩)

/-- The identity `X³ - m - (X - m)³ = 3 (m X² - m² X + k)` for `3 k = m³ - m`, which records the
reduction of `X³ - m` modulo `3` as the cube `(X - m)³`. -/
private theorem C_three_mul_eq_sub_pow {k : ℤ} (hk : m ^ 3 - m = 3 * k) :
    C (3 : ℤ) * (C m * X ^ 2 - C (m ^ 2) * X + C k) = X ^ 3 - C m - (X - C m) ^ 3 := by
  have hk' : (3 : ℤ[X]) * C k = C m ^ 3 - C m := by
    rw [← C_pow, ← C_sub, hk, C_mul, map_ofNat]
  rw [map_ofNat, C_pow]
  linear_combination hk'

/-- For `m` prime to `3`, the integer `(m³ - m) / 3` is divisible by `3` exactly when
`m² ≡ 1 (mod 9)`. -/
private theorem three_dvd_iff_sq_modEq {k : ℤ} (hk : m ^ 3 - m = 3 * k) (h3 : ¬ (3 : ℤ) ∣ m) :
    (3 : ℤ) ∣ k ↔ m ^ 2 ≡ 1 [ZMOD 9] := by
  rw [Int.modEq_comm, Int.modEq_iff_dvd]
  have hcop : IsCoprime (9 : ℤ) m := by
    rw [show (9 : ℤ) = 3 ^ 2 by norm_num]
    exact (Int.prime_three.coprime_iff_not_dvd.mpr h3).pow_left
  constructor
  · rintro ⟨j, rfl⟩
    exact hcop.dvd_of_dvd_mul_right ⟨j, by linear_combination hk⟩
  · rintro ⟨j, hj⟩
    refine ⟨m * j, mul_left_cancel₀ (three_ne_zero (α := ℤ)) ?_⟩
    linear_combination -hk + m * hj

/-- **The prime `3` and the index of a cube root.** If `θ³ = m` with `m` squarefree and not a
unit, then `3` divides `[𝓞 K : ℤ[θ]]` exactly when `m² ≡ 1 (mod 9)`. -/
theorem three_dvd_index_iff_of_pow_three_eq (hθ : θ.val ^ 3 = m) (hm : Squarefree m)
    (hu : ¬ IsUnit m) : 3 ∣ θ.index ↔ m ^ 2 ≡ 1 [ZMOD 9] := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  by_cases h3 : (3 : ℤ) ∣ m
  · exact iff_of_false (θ.not_dvd_index_of_pow_eq_of_dvd hθ hm (p := 3) h3)
      fun h9 ↦ not_three_dvd_of_sq_modEq h9 h3
  obtain ⟨k, hk⟩ : (3 : ℤ) ∣ m ^ 3 - m := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (m ^ 3 - m) 3).mp (by
      push_cast
      rw [ZMod.pow_card, sub_self])
    exact_mod_cast h
  rw [← three_dvd_iff_sq_modEq hk h3, ← not_iff_not]
  have hΦ : ∀ _ : Unit, (X - C m).map (Int.castRingHom (ZMod 3)) = X - C (m : ZMod 3) := by
    simp
  rw [θ.not_dvd_index_iff (φ := fun _ : Unit ↦ X - C (m : ZMod 3)) (Φ := fun _ ↦ X - C m)
    (e := fun _ ↦ 3) (H := C m * X ^ 2 - C (m ^ 2) * X + C k) (fun _ ↦ irreducible_X_sub_C _)
    (fun _ ↦ monic_X_sub_C _) (fun _ _ _ ↦ Subsingleton.elim ..) (fun _ ↦ by norm_num) hΦ
    (by rw [minpoly_int_eq_X_pow_sub_C hθ hm hu, Fintype.prod_unique]
        exact_mod_cast C_three_mul_eq_sub_pow hk)]
  simp only [forall_const, OfNat.ofNat_ne_one, false_or, dvd_iff_isRoot, IsRoot.def, eval_map]
  have hk3 := ZMod.intCast_zmod_eq_zero_iff_dvd k 3
  rw [Nat.cast_ofNat] at hk3
  rw [not_iff_not, ← hk3]
  simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X_pow, eval₂_X, Int.coe_castRingHom,
    Int.cast_pow]
  rw [show (m : ZMod 3) * m ^ 2 - m ^ 2 * m + k = k by ring]

/-- A prime dividing neither `3` nor `m` does not divide the index of a cube root of `m`, since it
does not divide the discriminant `-27 m²` of `X³ - m`. -/
private theorem not_dvd_index_of_pow_three_eq_of_not_dvd (hθ : θ.val ^ 3 = m) (hm : Squarefree m)
    (hu : ¬ IsUnit m) {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hpm : ¬ (p : ℤ) ∣ m) :
    ¬ p ∣ θ.index := by
  apply θ.not_dvd_index_of_not_dvd_discr_minpoly
  have hpZ := Nat.prime_iff_prime_int.mp hp
  rw [minpoly_int_eq_X_pow_sub_C hθ hm hu, discr_X_pow_three_sub_C,
    show (-27 : ℤ) = -((3 : ℕ) ^ 3) by norm_num, neg_mul, dvd_neg]
  intro h
  rcases hpZ.dvd_or_dvd h with h | h
  · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      (Int.natCast_dvd_natCast.mp (hpZ.dvd_of_dvd_pow h)))
  · exact hpm (hpZ.dvd_of_dvd_pow h)

/-- **Only `3` can divide the index of a cube root.** If `θ³ = m` with `m` squarefree and not a
unit, then every prime dividing `[𝓞 K : ℤ[θ]]` is `3`. -/
theorem eq_three_of_dvd_index_of_pow_three_eq (hθ : θ.val ^ 3 = m) (hm : Squarefree m)
    (hu : ¬ IsUnit m) {p : ℕ} (hp : p.Prime) (hpi : p ∣ θ.index) : p = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hp3
  exact θ.not_dvd_index_of_pow_three_eq_of_not_dvd hθ hm hu hp hp3
    (fun hpm ↦ θ.not_dvd_index_of_pow_eq_of_dvd hθ hm hpm hpi) hpi

/-- **The index of a cube root, generic case.** If `θ³ = m` with `m` squarefree and
`m² ≢ 1 (mod 9)`, then `ℤ[θ]` is the full ring of integers. -/
theorem index_eq_one_of_pow_three_eq (hθ : θ.val ^ 3 = m) (hm : Squarefree m)
    (h9 : ¬ m ^ 2 ≡ 1 [ZMOD 9]) : θ.index = 1 := by
  have hu := not_isUnit_of_not_sq_modEq h9
  refine Nat.eq_one_iff_not_exists_prime_dvd.mpr fun p hp hpi ↦ ?_
  obtain rfl := θ.eq_three_of_dvd_index_of_pow_three_eq hθ hm hu hp hpi
  exact (θ.three_dvd_index_iff_of_pow_three_eq hθ hm hu).not.mpr h9 hpi

/-- **The index of a cube root, exceptional case.** If `θ³ = m` with `m` squarefree, not a unit,
and `m² ≡ 1 (mod 9)`, then `ℤ[θ]` has index `3` in the ring of integers. -/
theorem index_eq_three_of_pow_three_eq (hθ : θ.val ^ 3 = m) (hm : Squarefree m)
    (hu : ¬ IsUnit m) (h9 : m ^ 2 ≡ 1 [ZMOD 9]) : θ.index = 3 := by
  have h3m := not_three_dvd_of_sq_modEq h9
  obtain ⟨j, hj⟩ := (θ.three_dvd_index_iff_of_pow_three_eq hθ hm hu).mpr h9
  -- The index formula `index² · discr K = -27 m²` rules out `9 ∣ index`, as `3 ∤ m`.
  have hformula := θ.discr_minpoly_eq_index_sq_mul_discr
  rw [minpoly_int_eq_X_pow_sub_C hθ hm hu, discr_X_pow_three_sub_C] at hformula
  have hj3 : ¬ 3 ∣ j := by
    rintro ⟨i, rfl⟩
    apply h3m
    have h81 : (81 : ℤ) ∣ 27 * m ^ 2 := by
      refine ⟨-(i : ℤ) ^ 2 * NumberField.discr K, ?_⟩
      rw [hj] at hformula
      push_cast at hformula
      linear_combination -hformula
    have : (3 : ℤ) ∣ m ^ 2 := by
      generalize m ^ 2 = t at h81
      omega
    exact Int.prime_three.dvd_of_dvd_pow this
  rw [hj, Nat.mul_eq_left (by norm_num)]
  refine Nat.eq_one_iff_not_exists_prime_dvd.mpr fun p hp hpj ↦ ?_
  obtain rfl := θ.eq_three_of_dvd_index_of_pow_three_eq hθ hm hu hp
    (hj ▸ dvd_mul_of_dvd_right hpj 3)
  exact hj3 hpj

end IntegralPrimitiveElement

variable (hK : Module.finrank ℚ K = 3) {θ : 𝓞 K} (hθ : θ ^ 3 = m) (hm : Squarefree m)
include hK hθ hm

/-- **Monogenicity of pure cubic fields.** In a cubic number field, a cube root `θ` of a
squarefree integer `m ≠ ±1` generates the ring of integers, `𝓞 K = ℤ[θ]`, exactly when
`m² ≢ 1 (mod 9)`. -/
theorem adjoin_int_eq_top_iff_of_pow_three_eq (hu : ¬ IsUnit m) :
    Algebra.adjoin ℤ {θ} = ⊤ ↔ ¬ m ^ 2 ≡ 1 [ZMOD 9] := by
  let θ' := IntegralPrimitiveElement.ofPowThreeEq hK hθ hm hu
  rw [show θ = θ'.val from rfl, ← IntegralPrimitiveElement.adjoin_def,
    ← IntegralPrimitiveElement.index_eq_one_iff]
  refine ⟨fun h h9 ↦ ?_, θ'.index_eq_one_of_pow_three_eq hθ hm⟩
  rw [θ'.index_eq_three_of_pow_three_eq hθ hm hu h9] at h
  exact absurd h (by norm_num)

/-- **The discriminant of a pure cubic field, generic case.** If a cubic number field contains a
cube root of a squarefree integer `m` with `m² ≢ 1 (mod 9)`, then its discriminant is `-27 m²`. -/
theorem discr_eq_of_pow_three_eq_of_not_modEq (h9 : ¬ m ^ 2 ≡ 1 [ZMOD 9]) :
    NumberField.discr K = -27 * m ^ 2 := by
  have hu := not_isUnit_of_not_sq_modEq h9
  let θ' := IntegralPrimitiveElement.ofPowThreeEq hK hθ hm hu
  have h := θ'.discr_minpoly_eq_index_sq_mul_discr
  rw [θ'.index_eq_one_of_pow_three_eq hθ hm h9] at h
  rw [minpoly_int_eq_X_pow_sub_C (θ := θ'.val) hθ hm hu, discr_X_pow_three_sub_C] at h
  push_cast at h
  linear_combination -h

/-- **The discriminant of a pure cubic field, exceptional case.** If a cubic number field contains
a cube root of a squarefree integer `m ≠ ±1` with `m² ≡ 1 (mod 9)`, then its discriminant is
`-3 m²`. -/
theorem discr_eq_of_pow_three_eq_of_modEq (hu : ¬ IsUnit m) (h9 : m ^ 2 ≡ 1 [ZMOD 9]) :
    NumberField.discr K = -3 * m ^ 2 := by
  let θ' := IntegralPrimitiveElement.ofPowThreeEq hK hθ hm hu
  have h := θ'.discr_minpoly_eq_index_sq_mul_discr
  rw [θ'.index_eq_three_of_pow_three_eq hθ hm hu h9] at h
  rw [minpoly_int_eq_X_pow_sub_C (θ := θ'.val) hθ hm hu, discr_X_pow_three_sub_C] at h
  push_cast at h
  exact mul_left_cancel₀ (by norm_num : (9 : ℤ) ≠ 0) (by linear_combination -h)

end TauCeti.NumberField
