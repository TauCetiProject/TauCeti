/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Basic
import TauCeti.Algebra.Squarefree
import TauCeti.Examples.NumberTheory.NumberField.RestrictedRamification.Roots
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.NumberTheory.Multiquadratic.SquareClass.Rational
import TauCeti.NumberTheory.NumberField.RestrictedRamification.Quadratic
import TauCeti.NumberTheory.NumberField.Unramified.Subextension

/-!
# Checks: the fields of degree at most two unramified outside `2`

Hermite's theorem `TauCeti.RestrictedRamification.finite_unramifiedOutside_of_finrank_le` says
that only finitely many subextensions of `Ω / ℚ` of bounded degree are unramified outside a finite
set `S` of places. For `S` the places above `2` and degree at most two they are exactly `ℚ`
together with those of `ℚ(i)`, `ℚ(√2)` and `ℚ(√-2)` that lie in `Ω`, the quadratic fields of
discriminant `-4`, `8` and `-8`.

A quadratic subfield is `ℚ(x)` with `x² = a` a squarefree integer
(`TauCeti.IntermediateField.exists_sq_mem_range_adjoin_simple_eq_of_finrank_eq_two`, then the
squarefree part). An odd prime `p ∣ a` ramifies in `ℚ(x)` and lies below no place above `2`
(`TauCeti.RestrictedRamification.notMem_maxUnramifiedOutside_of_sq_eq_of_dvd`), which is
excluded. So `|a|` is a squarefree power of `2`, and `a ≠ 1` as `x ∉ ℚ`; hence
`a ∈ {-1, 2, -2}` (`Int.squarefree_and_forall_odd_prime_not_dvd_iff`). Conversely the roots
of `X² + 1`, `X² - 2` and `X² + 2` lie in `ℚ_S`
(`Examples/NumberTheory/NumberField/RestrictedRamification/Roots.lean`).

## Main results

* `TauCeti.Examples.RestrictedRamification.notMem_maxUnramifiedOutside_two_of_sq_eq_of_dvd`: an
  odd prime dividing a squarefree radicand `a` keeps the root of `X² - a` out of `ℚ_S`.
* `TauCeti.Examples.RestrictedRamification.unramifiedOutside_two_iff_of_finrank_eq_two`: a
  quadratic subfield of `Ω` is unramified outside `2` iff it is `ℚ(x)` with
  `x² ∈ {-1, 2, -2}`.
* `TauCeti.Examples.RestrictedRamification.setOf_unramifiedOutside_two_finrank_le_two`: the
  subextensions of degree at most two unramified outside `2` are `ℚ` and those fields `ℚ(x)`.
-/

public section

open IntermediateField Module

open scoped NumberField

namespace TauCeti.Examples.RestrictedRamification

open TauCeti.RestrictedRamification IsDedekindDomain

/-- **An odd prime dividing a squarefree radicand keeps the root out of `ℚ_S`, `S` the places
above `2`.** If `x² = a` with `a` a squarefree integer and an odd prime `p` divides `a`, then
`x ∉ ℚ_S`: no place above `2` lies above `p`. -/
theorem notMem_maxUnramifiedOutside_two_of_sq_eq_of_dvd {Ω : Type*} [Field Ω] [Algebra ℚ Ω]
    {x : Ω} {a : ℤ} (hsf : Squarefree a) (hx : x ^ 2 = a) {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hpa : (p : ℤ) ∣ a) :
    x ∉ maxUnramifiedOutside ℚ Ω {v | (2 : 𝓞 ℚ) ∈ v.asIdeal} := by
  obtain ⟨m, rfl⟩ := hodd
  refine notMem_maxUnramifiedOutside_of_sq_eq_of_dvd hsf hx hp hpa
    fun v h2 hpv ↦ v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  -- `2 ∈ v` and `2m + 1 ∈ v` give `1 ∈ v`.
  convert sub_mem hpv (v.asIdeal.mul_mem_left (m : 𝓞 ℚ) h2) using 1
  push_cast
  ring

variable {Ω : Type*} [Field Ω] [CharZero Ω]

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
      TauCeti.Multiquadratic.exists_squarefree_root_adjoin_eq (ι := Unit) (fun _ ↦ hb0)
        (root := fun _ ↦ y) fun _ ↦ hb
    simp only [Set.range_const] at hxy
    have hx' : x () ^ 2 = (a () : Ω) := by rw [hx (), map_intCast]
    have hxL : ℚ⟮x ()⟯ = L := by
      rw [← hyL, ← hxy, Set.range_unique]
    -- `a ≠ 1`: a square radicand would give `ℚ(x) = ℚ`, of degree one.
    have ha1 : a () ≠ 1 := by
      intro h
      have hbot := (TauCeti.IntermediateField.adjoin_simple_eq_bot_iff_isSquare (hx ())).2
        (by rw [h, Int.cast_one]; exact IsSquare.one)
      rw [hxL] at hbot
      rw [hbot, IntermediateField.finrank_bot] at hL
      exact absurd hL (by norm_num)
    have hxS := hle (hxL ▸ mem_adjoin_simple_self ℚ (x ()))
    refine ⟨x (), ?_, hxL⟩
    rcases ((Int.squarefree_and_forall_odd_prime_not_dvd_iff (a ())).mp ⟨hsf (),
        fun p hp hpo hpa ↦
          notMem_maxUnramifiedOutside_two_of_sq_eq_of_dvd (hsf ()) hx' hp hpo hpa hxS⟩).resolve_left
        ha1 with
      h | h | h <;> simp [hx', h]
  · rintro ⟨x, hx, rfl⟩
    refine adjoin_simple_le_iff.2 ?_
    rcases hx with hx | hx | hx
    · exact mem_maxUnramifiedOutside_two_of_sq_eq_neg_one hx
    · exact mem_maxUnramifiedOutside_two_of_sq_eq_two hx
    · exact mem_maxUnramifiedOutside_two_of_sq_eq_neg_two hx

/-- **Hermite's finite set for `S = {2, ∞}` and degree at most two.** The subextensions of
`Ω / ℚ` of degree at most two that are unramified at every finite place not above `2` are `ℚ` and
the fields `ℚ(x)` for `x ∈ Ω` with `x² ∈ {-1, 2, -2}`: those of `ℚ(i)`, `ℚ(√2)` and `ℚ(√-2)` that
lie in `Ω`. -/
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
      -- `ℚ(x) = ℚ` if `x² = c` is a rational square, and `[ℚ(x) : ℚ] = 2` otherwise.
      by_cases hsq : IsSquare c
      · rw [(TauCeti.IntermediateField.adjoin_simple_eq_bot_iff_isSquare hc).2 hsq]
        exact ⟨inferInstance, by simp,
          fun v _ ↦ IntermediateField.isUnramifiedIn_bot ℚ Ω v.asIdeal⟩
      · have h := TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hc hsq
        exact ⟨Module.finite_of_finrank_eq_succ h, h.le,
          (unramifiedOutside_two_iff_of_finrank_eq_two h).2 ⟨x, hx, rfl⟩⟩

end TauCeti.Examples.RestrictedRamification
