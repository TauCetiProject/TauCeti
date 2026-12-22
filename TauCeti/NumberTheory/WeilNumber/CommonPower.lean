/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import TauCeti.NumberTheory.WeilNumber.Basic

import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import TauCeti.NumberTheory.WeilNumber.Prime

/-!
# Weil numbers with equal slopes have a common power

Let `π` and `π₀` be algebraic integers of a number field `K` which are Weil numbers of the same
weight `n` for the bases `p ^ a` and `p ^ b`. At a prime `v` of `𝓞 K` over `p`, the *slopes*
`ord_v π / ord_v (p ^ a)` and `ord_v π₀ / ord_v (p ^ b)` agree exactly when
`ord_v π₀ * a = ord_v π * b`, that is, when `v.valuation K π₀ ^ a = v.valuation K π ^ b`.
If this holds at every prime over `p`, then `π₀ ^ (a * t) = π ^ (b * t)` for some `t > 0`,
and the condition is also necessary for `π` and `π₀` to have a common power. This is used to compare
Frobenius elements of different finite base fields through their slopes.

For example, in `ℚ(√-2)` the numbers `π = 2` (with `p ^ a = 4`) and `π₀ = 2 * √-2` (with
`p ^ b = 8`) have weight `1` and slope `1 / 2` at the prime over `2`, and `π₀ ^ 4 = π ^ 6`.

## Main results

* `TauCeti.IsWeilNumber.valuation_eq_one_of_natCast_notMem`: an integral Weil number for the base
  `p ^ a` is a unit at every prime of `𝓞 K` not containing `p`.
* `TauCeti.IsWeilNumber.exists_pow_mul_eq_pow_mul_of_forall_valuation_pow_eq`: equal slopes at the
  primes over `p` give `π₀ ^ (a * t) = π ^ (b * t)` for some `t > 0`.
* `TauCeti.IsWeilNumber.exists_pow_eq_pow_iff_forall_valuation_pow_eq`: `π₀` and `π` have a
  common power if and only if they have equal slopes at the primes over `p`.
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti

namespace IsWeilNumber

variable {K : Type*} [Field K] [NumberField K] {p a b : ℕ} {n : ℤ} {π π₀ : K}

/-- A Weil number for the base `p ^ a` which is an algebraic integer is a unit at every prime of
`𝓞 K` that does not contain `p`. Here `p` need not be prime. -/
theorem valuation_eq_one_of_natCast_notMem (h : IsWeilNumber ((p : ℝ) ^ a) n π)
    (hπ : IsIntegral ℤ π) (v : HeightOneSpectrum (𝓞 K)) (hv : (p : 𝓞 K) ∉ v.asIdeal) :
    v.valuation K π = 1 := by
  have h' : IsWeilNumber ((p ^ a : ℕ) : ℝ) n π := by rwa [Nat.cast_pow]
  have hu := isPrimeWeilNumber_iff_mem_unit (u := Units.mk0 π h.ne_zero) |>.mp
    (h'.isPrimeWeilNumber hπ)
  refine Set.unit_valuation_eq_one _ K ⟨_, hu.2⟩ fun hmem ↦ hv (v.isPrime.mem_of_pow_mem a ?_)
  rw [← Nat.cast_pow]
  exact hmem

variable (hπ : IsIntegral ℤ π) (hπ₀ : IsIntegral ℤ π₀) (h : IsWeilNumber ((p : ℝ) ^ a) n π)
  (h₀ : IsWeilNumber ((p : ℝ) ^ b) n π₀)
include hπ hπ₀ h h₀

/-- Let `π` and `π₀` be algebraic integers of a number field which are Weil numbers of the same
weight for the bases `p ^ a` and `p ^ b`. If `ord_v π₀ * a = ord_v π * b` at every prime `v`
over `p`, then `π₀ ^ (a * t) = π ^ (b * t)` for some `t > 0`. -/
theorem exists_pow_mul_eq_pow_mul_of_forall_valuation_pow_eq
    (hv : ∀ v : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ v.asIdeal →
      v.valuation K π₀ ^ a = v.valuation K π ^ b) :
    ∃ t : ℕ, 0 < t ∧ π₀ ^ (a * t) = π ^ (b * t) := by
  have hval (v : HeightOneSpectrum (𝓞 K)) : v.valuation K (π₀ ^ a / π ^ b) = 1 := by
    have heq : v.valuation K π₀ ^ a = v.valuation K π ^ b := by
      by_cases hp : (p : 𝓞 K) ∈ v.asIdeal
      · exact hv v hp
      · rw [h₀.valuation_eq_one_of_natCast_notMem hπ₀ v hp,
          h.valuation_eq_one_of_natCast_notMem hπ v hp, one_pow, one_pow]
    rw [map_div₀, map_pow, map_pow, heq, div_self]
    exact pow_ne_zero _ ((Valuation.ne_zero_iff _).mpr h.ne_zero)
  have hint : IsIntegral ℤ (π₀ ^ a / π ^ b) := by
    obtain ⟨z, hz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K _
      fun v ↦ (hval v).le
    exact hz ▸ z.isIntegral_coe
  have hnorm (σ : K →+* ℂ) : ‖σ (π₀ ^ a / π ^ b)‖ = 1 := by
    have hp : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
    rw [map_div₀, map_pow, map_pow, norm_div, norm_pow, norm_pow, h₀.norm_apply_eq,
      h.norm_apply_eq, Real.rpow_pow_comm (pow_nonneg hp b), pow_right_comm,
      ← Real.rpow_pow_comm (pow_nonneg hp a), div_self]
    exact pow_ne_zero _ (Real.rpow_pos_of_pos h.pos _).ne'
  obtain ⟨t, ht, hpow⟩ := Embeddings.pow_eq_one_of_norm_eq_one K ℂ hint hnorm
  refine ⟨t, ht, ?_⟩
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (pow_ne_zero _ h.ne_zero))] at hpow
  rwa [pow_mul, pow_mul]

/-- Let `π` and `π₀` be algebraic integers of a number field which are Weil numbers of the same
weight for the bases `p ^ a` and `p ^ b`. Then `π₀` and `π` have a common power if and only if
`ord_v π₀ * a = ord_v π * b` at every prime `v` over `p`. -/
theorem exists_pow_eq_pow_iff_forall_valuation_pow_eq :
    (∃ m k : ℕ, m ≠ 0 ∧ k ≠ 0 ∧ π₀ ^ m = π ^ k) ↔
      ∀ v : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ v.asIdeal →
        v.valuation K π₀ ^ a = v.valuation K π ^ b := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact (pow_zero (p : ℝ) ▸ h.one_lt).false
  have hb : b ≠ 0 := by
    rintro rfl
    exact (pow_zero (p : ℝ) ▸ h₀.one_lt).false
  constructor
  · rintro ⟨m, k, hm, -, hpow⟩ v -
    rcases eq_or_ne n 0 with rfl | hn
    · -- In weight `0` both numbers are roots of unity, hence units at `v`.
      have hunit {x : K} (hx : IsIntegral ℤ x) (hx1 : ∀ σ : K →+* ℂ, ‖σ x‖ = 1) :
          v.valuation K x = 1 := by
        obtain ⟨t, ht, h1⟩ := Embeddings.pow_eq_one_of_norm_eq_one K ℂ hx hx1
        exact (pow_eq_one_iff_of_nonneg zero_le ht.ne').mp (by rw [← map_pow, h1, map_one])
      rw [hunit hπ₀ fun σ ↦ by simp [h₀.norm_apply_eq], hunit hπ fun σ ↦ by simp [h.norm_apply_eq],
        one_pow, one_pow]
    -- Comparing absolute values at one complex embedding gives `b * m = a * k`.
    have hbm : b * m = a * k := by
      obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := inferInstance
      have hp : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
      have hp1 : (p : ℝ) ≠ 1 := fun hp1 ↦ h.one_lt.ne' (by rw [hp1, one_pow])
      have hp0 : (p : ℝ) ≠ 0 := fun hp0 ↦ by
        exact (h.one_lt.trans_le (by rw [hp0, zero_pow ha])).not_ge zero_le_one
      have h1 := congrArg (fun x ↦ ‖σ x‖) hpow
      simp only [map_pow, norm_pow, h₀.norm_apply_eq, h.norm_apply_eq] at h1
      simp only [← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul hp,
        ← Real.rpow_mul_natCast hp] at h1
      rw [Real.rpow_right_inj (hp.lt_of_ne' hp0) hp1] at h1
      have hn2 : (n : ℝ) / 2 ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hn) two_ne_zero
      have h2 : ((b : ℝ) * m) * ((n : ℝ) / 2) = ((a : ℝ) * k) * ((n : ℝ) / 2) := by
        linear_combination h1
      exact_mod_cast mul_right_cancel₀ hn2 h2
    refine (pow_left_inj₀ zero_le zero_le hm).mp ?_
    rw [← pow_mul, mul_comm, pow_mul, ← map_pow, hpow, map_pow, ← pow_mul, ← pow_mul,
      mul_comm k, ← hbm]
  · intro hv
    obtain ⟨t, ht, hpow⟩ :=
      exists_pow_mul_eq_pow_mul_of_forall_valuation_pow_eq hπ hπ₀ h h₀ hv
    exact ⟨a * t, b * t, mul_ne_zero ha ht.ne', mul_ne_zero hb ht.ne', hpow⟩

end IsWeilNumber

end TauCeti
