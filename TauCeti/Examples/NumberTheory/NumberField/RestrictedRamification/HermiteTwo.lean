/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import TauCeti.Algebra.Squarefree
import TauCeti.Examples.NumberTheory.NumberField.RestrictedRamification.Roots
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
import TauCeti.NumberTheory.Multiquadratic.SquareClass.Rational
import TauCeti.NumberTheory.NumberField.Unramified.Subextension
import TauCeti.NumberTheory.NumberField.RestrictedRamification.Roots

/-!
# Checks: the fields of degree at most two unramified outside `2`

Hermite's theorem `TauCeti.RestrictedRamification.finite_unramifiedOutside_of_finrank_le` says
that only finitely many subextensions of `Ω / ℚ` of bounded degree are unramified outside a finite
set `S` of places. For `S` the places above `2` and degree at most two they are exactly `ℚ`,
`ℚ(i)`, `ℚ(√2)` and `ℚ(√-2)`, the quadratic fields of discriminant `-4`, `8` and `-8`.

A quadratic subfield is `ℚ(x)` with `x² = a` a squarefree integer
(`TauCeti.IntermediateField.exists_sq_mem_range_adjoin_simple_eq_of_finrank_eq_two`, then the
squarefree part). An odd prime `p ∣ a` divides the discriminant `fundamentalDiscriminant a` of
`ℚ(x)`, so it ramifies there (`NumberField.not_dvd_discr_iff_isUnramifiedIn`), which is
excluded. So `|a|` is a squarefree power of `2`, and `a ≠ 1` as `x ∉ ℚ`; hence
`a ∈ {-1, 2, -2}`. Conversely the roots of `X² + 1`, `X² - 2` and `X² + 2` lie in `ℚ_S`
(`TauCeti.RestrictedRamification.mem_maxUnramifiedOutside_of_pow_eq`).

## Main results

* `TauCeti.Examples.RestrictedRamification.unramifiedOutside_two_iff_of_finrank_eq_two`: a
  quadratic subfield of `Ω` is unramified outside `2` iff it is `ℚ(x)` with
  `x² ∈ {-1, 2, -2}`.
* `TauCeti.Examples.RestrictedRamification.setOf_unramifiedOutside_two_finrank_le_two`: the
  subextensions of degree at most two unramified outside `2` are `ℚ` and those three fields.
-/

public section

open IntermediateField Module

open scoped NumberField

namespace TauCeti.Examples.RestrictedRamification

open TauCeti.Multiquadratic TauCeti.RestrictedRamification IsDedekindDomain

variable {Ω : Type*} [Field Ω] [CharZero Ω]

/-- A root of `X² + 2` lies in `ℚ_S`, `S` the places above `2`. -/
theorem mem_maxUnramifiedOutside_two_of_sq_eq_neg_two {x : Ω} (hx : x ^ 2 = -2) :
    x ∈ maxUnramifiedOutside ℚ Ω {v | (2 : 𝓞 ℚ) ∈ v.asIdeal} := by
  refine mem_maxUnramifiedOutside_of_pow_eq (a := algebraMap (𝓞 ℚ) ℚ (-2)) (n := 2) ?_
    two_ne_zero fun v hv ↦ ⟨by exact_mod_cast hv, ?_⟩
  · rw [map_neg, map_neg, map_ofNat, map_ofNat, hx]
  · exact (HeightOneSpectrum.valuation_eq_one_iff_notMem v).2 (by rwa [neg_mem_iff])

/-- **An odd prime dividing a squarefree radicand ramifies.** If `x² = a` with `a` a squarefree
integer that is not a rational square, and an odd prime `p` divides `a`, then `x ∉ ℚ_S` for `S` the
places above `2`: `p` divides the discriminant `fundamentalDiscriminant a` of `ℚ(x)`. -/
theorem notMem_maxUnramifiedOutside_two_of_dvd {a : ℤ} (hsf : Squarefree a)
    (hnsq : ¬ IsSquare ((a : ℤ) : ℚ)) {x : Ω} (hx : x ^ 2 = a) {p : ℕ} (hp : p.Prime)
    (hodd : Odd p) (hpa : (p : ℤ) ∣ a) :
    x ∉ maxUnramifiedOutside ℚ Ω {v | (2 : 𝓞 ℚ) ∈ v.asIdeal} := by
  obtain ⟨m, rfl⟩ := hodd
  refine notMem_maxUnramifiedOutside_of_not_isUnramifiedIn hp
    (fun v h2 hpv ↦ v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)) ?_
  · -- `2 ∈ v` and `2m + 1 ∈ v` give `1 ∈ v`.
    convert sub_mem hpv (v.asIdeal.mul_mem_left (m : 𝓞 ℚ) h2) using 1
    push_cast
    ring
  have hx' : x ^ 2 = algebraMap ℤ Ω a := by rw [hx, eq_intCast]
  -- `ℚ(x)` has discriminant `fundamentalDiscriminant a`, divisible by `p`.
  have hd := discr_adjoin_singleton_eq_fundamentalDiscriminant hsf hx' hnsq
  extract_lets hint at hd
  have hfin := adjoin.finiteDimensional hint
  have : NumberField ℚ⟮x⟯ := { to_finiteDimensional := hfin }
  rw [← NumberField.not_dvd_discr_iff_isUnramifiedIn ℚ⟮x⟯ (𝓞 ℚ⟮x⟯)
    (Nat.prime_iff_prime_int.1 hp), not_not, hd]
  rcases eq_or_ne (a % 4) 1 with h4 | h4
  · rwa [fundamentalDiscriminant_of_mod_four_eq_one h4]
  · rw [fundamentalDiscriminant_of_mod_four_ne_one h4]
    exact hpa.mul_left 4

/-- A squarefree integer that is not a square and has no odd prime factor is `-1`, `2` or `-2`. -/
theorem eq_neg_one_or_eq_two_or_eq_neg_two {a : ℤ} (hsf : Squarefree a)
    (hnsq : ¬ IsSquare ((a : ℤ) : ℚ)) (hodd : ∀ p : ℕ, p.Prime → Odd p → ¬ (p : ℤ) ∣ a) :
    a = -1 ∨ a = 2 ∨ a = -2 := by
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd a.natAbs with ⟨k, hk⟩ | ⟨p, hp, hpa, hpo⟩
  · have hk1 : k ≤ 1 := by
      by_contra! h
      have h4 : 2 * 2 ∣ a.natAbs := hk ▸ (pow_dvd_pow 2 h : 2 ^ 2 ∣ 2 ^ k)
      exact absurd (Nat.isUnit_iff.1 (Int.squarefree_natAbs.2 hsf 2 h4)) (by norm_num)
    interval_cases k
    · rcases Int.natAbs_eq_iff.1 hk with h | h
      · exact absurd ⟨1, by simp [h]⟩ hnsq
      · simp [h]
    · rcases Int.natAbs_eq_iff.1 hk with h | h <;> simp [h]
  · exact absurd (Int.natCast_dvd.2 hpa) (hodd p hp hpo)

/-- **The quadratic fields unramified outside `2`.** A subextension `L` of `Ω / ℚ` of degree two
is unramified at every finite place not above `2` exactly when `L = ℚ(x)` for a root `x` of
`X² + 1`, `X² - 2` or `X² + 2`. -/
theorem unramifiedOutside_two_iff_of_finrank_eq_two {L : IntermediateField ℚ Ω}
    (hL : finrank ℚ L = 2) :
    (∀ v ∉ {v : HeightOneSpectrum (𝓞 ℚ) | (2 : 𝓞 ℚ) ∈ v.asIdeal},
        Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) ↔
      ∃ x : Ω, (x ^ 2 = -1 ∨ x ^ 2 = 2 ∨ x ^ 2 = -2) ∧ ℚ⟮x⟯ = L := by
  have : FiniteDimensional ℚ L := Module.finite_of_finrank_eq_succ hL
  rw [← le_maxUnramifiedOutside_iff]
  constructor
  · intro hle
    -- `L = ℚ(y)` with `y² ∈ ℚ`, and then `L = ℚ(x)` with `x² = a` a squarefree integer.
    obtain ⟨y, -, hyb, ⟨b, hb⟩, hyL⟩ :=
      TauCeti.IntermediateField.exists_sq_mem_range_adjoin_simple_eq_of_finrank_eq_two hL
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [map_zero, sq_eq_zero_iff] at hb
      exact hyb (hb ▸ zero_mem _)
    obtain ⟨a, -, x, hsf, -, -, -, hx, hxy⟩ :=
      exists_squarefree_root_adjoin_eq (ι := Unit) (fun _ ↦ hb0) (root := fun _ ↦ y)
        fun _ ↦ hb
    simp only [Set.range_const] at hxy
    have hx' : x () ^ 2 = (a () : Ω) := by rw [hx (), map_intCast]
    have hxL : ℚ⟮x ()⟯ = L := by
      rw [← hyL, ← hxy, Set.range_unique]
    -- `a` is not a square, since `x ∉ ℚ`.
    have hnsq : ¬ IsSquare ((a () : ℤ) : ℚ) := by
      rintro ⟨r, hr⟩
      have hxq : x () ∈ (⊥ : IntermediateField ℚ Ω) := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show x () ^ 2 = algebraMap ℚ Ω r ^ 2 by
            rw [hx', ← map_pow, sq, ← hr]; simp) with h | h
        · exact h ▸ IntermediateField.algebraMap_mem _ r
        · exact h ▸ neg_mem (IntermediateField.algebraMap_mem _ r)
      have h1 : finrank ℚ ℚ⟮x ()⟯ = 1 := by
        rw [(adjoin_simple_eq_bot_iff.2 hxq), IntermediateField.finrank_bot]
      rw [hxL, hL] at h1
      exact absurd h1 (by norm_num)
    have hxS := hle (hxL ▸ mem_adjoin_simple_self ℚ (x ()))
    refine ⟨x (), ?_, hxL⟩
    rcases eq_neg_one_or_eq_two_or_eq_neg_two (hsf ()) hnsq fun p hp hpo hpa ↦
        notMem_maxUnramifiedOutside_two_of_dvd (hsf ()) hnsq hx' hp hpo hpa hxS with
      h | h | h <;> simp [hx', h]
  · rintro ⟨x, hx, rfl⟩
    refine adjoin_simple_le_iff.2 ?_
    rcases hx with hx | hx | hx
    · exact mem_maxUnramifiedOutside_two_of_sq_eq_neg_one hx
    · exact mem_maxUnramifiedOutside_two_of_sq_eq_two hx
    · exact mem_maxUnramifiedOutside_two_of_sq_eq_neg_two hx

/-- **Hermite's finite set for `S = {2, ∞}` and degree at most two.** The subextensions of
`Ω / ℚ` of degree at most two that are unramified at every finite place not above `2` are `ℚ` and
the fields `ℚ(x)` with `x² ∈ {-1, 2, -2}`: `ℚ`, `ℚ(i)`, `ℚ(√2)` and `ℚ(√-2)`. -/
theorem setOf_unramifiedOutside_two_finrank_le_two :
    {L : IntermediateField ℚ Ω | FiniteDimensional ℚ L ∧ finrank ℚ L ≤ 2 ∧
      ∀ v ∉ {v : HeightOneSpectrum (𝓞 ℚ) | (2 : 𝓞 ℚ) ∈ v.asIdeal},
        Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal} =
      insert ⊥ {L | ∃ x : Ω, (x ^ 2 = -1 ∨ x ^ 2 = 2 ∨ x ^ 2 = -2) ∧ ℚ⟮x⟯ = L} := by
  ext L
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
  constructor
  · rintro ⟨hfin, hle, hL⟩
    have hpos := finrank_pos (R := ℚ) (M := L)
    rcases (show finrank ℚ L = 1 ∨ finrank ℚ L = 2 by omega) with h | h
    · exact Or.inl (finrank_eq_one_iff.1 h)
    · exact Or.inr ((unramifiedOutside_two_iff_of_finrank_eq_two h).1 hL)
  · rintro (rfl | ⟨x, hx, rfl⟩)
    · exact ⟨inferInstance, by simp,
        fun v _ ↦ IntermediateField.isUnramifiedIn_bot ℚ Ω v.asIdeal⟩
    · obtain ⟨c, hc⟩ : ∃ c : ℚ, x ^ 2 = algebraMap ℚ Ω c := by
        rcases hx with hx | hx | hx
        exacts [⟨-1, by simp [hx]⟩, ⟨2, by simp [hx]⟩, ⟨-2, by simp [hx]⟩]
      have hint : IsIntegral ℚ x := IsIntegral.of_pow two_pos (hc ▸ isIntegral_algebraMap)
      have := adjoin.finiteDimensional hint
      -- `x` is a root of `X² - c`, so `[ℚ(x) : ℚ] ≤ 2`.
      have h2 : finrank ℚ ℚ⟮x⟯ ≤ 2 := by
        rw [adjoin.finrank hint, Polynomial.natDegree_le_iff_degree_le]
        refine (minpoly.degree_le_of_ne_zero ℚ x (Polynomial.X_pow_sub_C_ne_zero two_pos c)
          (by simp [hc])).trans ?_
        rw [Polynomial.degree_X_pow_sub_C two_pos]
      refine ⟨this, h2, ?_⟩
      rcases (show finrank ℚ ℚ⟮x⟯ = 1 ∨ finrank ℚ ℚ⟮x⟯ = 2 by
        have := finrank_pos (R := ℚ) (M := ℚ⟮x⟯); omega) with h | h
      · rw [finrank_eq_one_iff.1 h]
        exact fun v _ ↦ IntermediateField.isUnramifiedIn_bot ℚ Ω v.asIdeal
      · exact (unramifiedOutside_two_iff_of_finrank_eq_two h).2 ⟨x, hx, rfl⟩

end TauCeti.Examples.RestrictedRamification
