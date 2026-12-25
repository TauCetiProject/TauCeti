/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilNumber.Prime

import TauCeti.NumberTheory.WeilNumber.Integral
import TauCeti.RingTheory.Valuation.Basic

/-!
# Weil numbers with equal slopes have a common power

Let `π` be a `p ^ a`-Weil number and `π₀` a `p ^ b`-Weil number in a number field `K`
(`TauCeti.IsPrimeWeilNumber`). At a prime `v` of `𝓞 K` over `p`, the *slopes*
`ord_v π / ord_v (p ^ a)` and `ord_v π₀ / ord_v (p ^ b)` agree exactly when
`ord_v π₀ * a = ord_v π * b`, that is, when `v.valuation K π₀ ^ a = v.valuation K π ^ b`.
If this holds at every prime over `p`, then `π₀ ^ (a * t) = π ^ (b * t)` for some `t > 0`.
Conversely, if `π` and `π₀` have the same weight and a common power, then their slopes agree; in
weight `0` this needs that `π` is an algebraic integer. This is used to compare Frobenius elements
of different finite base fields through their slopes.

For example, in `ℚ(√-2)` the numbers `π = 2` (with `p ^ a = 4`) and `π₀ = 2 * √-2` (with
`p ^ b = 8`) have weight `1` and slope `1 / 2` at the prime over `2`, and `π₀ ^ 4 = π ^ 6`.

## Main results

* `TauCeti.IsPrimeWeilNumber.exists_pow_mul_eq_pow_mul_of_forall_valuation_pow_eq`: equal slopes at
  the primes over `p` give `π₀ ^ (a * t) = π ^ (b * t)` for some `t > 0`.
* `TauCeti.IsPrimeWeilNumber.exists_pow_eq_pow_iff_forall_valuation_pow_eq`: if `π` and
  `π₀` have the same weight `n`, and `n ≠ 0` or `π` is an algebraic integer, then `π₀` and `π` have
  a common power if and only if they have equal slopes at the primes over `p`.

## References

* J. Tate, *Classes d'isogénie des variétés abéliennes sur un corps fini (d'après T. Honda)*,
  Séminaire Bourbaki 352 (1968/69), §3 Lemma 3 and §4 Lemmas 5 and 6, pp. 101–105.
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti

namespace IsPrimeWeilNumber

variable {K : Type*} [Field K] [NumberField K] {p a b : ℕ} {n n₀ : ℤ} {π π₀ : K}

/-- Let `π` be a `p ^ a`-Weil number and `π₀` a `p ^ b`-Weil number in a number field, of any
weights. If `ord_v π₀ * a = ord_v π * b` at every prime `v` over `p`, then
`π₀ ^ (a * t) = π ^ (b * t)` for some `t > 0`. Here `p` need not be prime. -/
theorem exists_pow_mul_eq_pow_mul_of_forall_valuation_pow_eq (h : IsPrimeWeilNumber (p ^ a) n π)
    (h₀ : IsPrimeWeilNumber (p ^ b) n₀ π₀)
    (hv : ∀ v : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ v.asIdeal →
      v.valuation K π₀ ^ a = v.valuation K π ^ b) :
    ∃ t : ℕ, 0 < t ∧ π₀ ^ (a * t) = π ^ (b * t) := by
  have ha : a ≠ 0 := by rintro rfl; simpa using h.one_lt
  have hb : b ≠ 0 := by rintro rfl; simpa using h₀.one_lt
  have hπb : π ^ b ≠ 0 := pow_ne_zero b h.ne_zero
  -- The quotient `π₀ ^ a / π ^ b` is a unit at every finite place.
  have hval (v : HeightOneSpectrum (𝓞 K)) : v.valuation K (π₀ ^ a / π ^ b) = 1 := by
    have heq : v.valuation K π₀ ^ a = v.valuation K π ^ b := by
      by_cases hp : (p : 𝓞 K) ∈ v.asIdeal
      · exact hv v hp
      · have hpow (c : ℕ) : ((p ^ c : ℕ) : 𝓞 K) ∉ v.asIdeal := fun hc ↦
          hp (v.isPrime.mem_of_pow_mem c (by rwa [← Nat.cast_pow]))
        rw [h₀.valuation_eq_one_of_natCast_notMem v (hpow b),
          h.valuation_eq_one_of_natCast_notMem v (hpow a), one_pow, one_pow]
    rw [map_div₀, map_pow, heq, ← map_pow, div_self ((Valuation.ne_zero_iff _).mpr hπb)]
  have hint {x : K} (hx : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K x = 1) :
      IsIntegral ℤ x := by
    obtain ⟨z, hz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K x
      fun v ↦ (hx v).le
    exact hz ▸ z.isIntegral_coe
  -- It is a Weil number for the base `p ^ (a * b)`. It and its inverse are integral, so its weight
  -- is `0`, and it is a root of unity.
  have hbase : ((p ^ b : ℕ) : ℝ) ^ a = ((p ^ a : ℕ) : ℝ) ^ b := by
    push_cast
    exact pow_right_comm _ _ _
  have hπ : IsWeilNumber (((p ^ a : ℕ) : ℝ) ^ b) n (π ^ b) :=
    (isWeilNumber_pow_iff hb (Nat.cast_nonneg _)).mpr h.isWeilNumber
  have hπ₀ : IsWeilNumber (((p ^ a : ℕ) : ℝ) ^ b) n₀ (π₀ ^ a) :=
    hbase ▸ (isWeilNumber_pow_iff ha (Nat.cast_nonneg _)).mpr h₀.isWeilNumber
  have hquot : IsWeilNumber (((p ^ a : ℕ) : ℝ) ^ b) (n₀ + -n) (π₀ ^ a / π ^ b) := by
    simpa only [div_eq_mul_inv] using hπ₀.mul hπ.inv
  have hle := hquot.nonneg_of_isIntegral (hint hval)
  have hge := hquot.inv.nonneg_of_isIntegral (hint fun v ↦ by rw [map_inv₀, hval, inv_one])
  have hweight : n₀ + -n = 0 := by omega
  rw [hweight] at hquot
  obtain ⟨t, ht, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (hquot.isOfFinOrder_of_isIntegral (hint hval))
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero t hπb)] at hpow
  exact ⟨t, ht, by rwa [pow_mul, pow_mul]⟩

/-- Let `π` be a `p ^ a`-Weil number and `π₀` a `p ^ b`-Weil number of the same weight `n` in a
number field. If `n = 0`, assume that `π` is an algebraic integer. Then `π₀` and `π` have a common
power if and only if `ord_v π₀ * a = ord_v π * b` at every prime `v` over `p`. -/
theorem exists_pow_eq_pow_iff_forall_valuation_pow_eq (h : IsPrimeWeilNumber (p ^ a) n π)
    (h₀ : IsPrimeWeilNumber (p ^ b) n π₀) (hπ : n = 0 → IsIntegral ℤ π) :
    (∃ m k : ℕ, m ≠ 0 ∧ k ≠ 0 ∧ π₀ ^ m = π ^ k) ↔
      ∀ v : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ v.asIdeal →
        v.valuation K π₀ ^ a = v.valuation K π ^ b := by
  have ha : a ≠ 0 := by rintro rfl; simpa using h.one_lt
  have hb : b ≠ 0 := by rintro rfl; simpa using h₀.one_lt
  refine ⟨fun ⟨m, k, hm, _, hpow⟩ v _ ↦ ?_, fun hv ↦ ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · -- In weight `0` both numbers are roots of unity, hence units at `v`.
      obtain ⟨t, ht, hπt⟩ :=
        isOfFinOrder_iff_pow_eq_one.mp (h.isWeilNumber.isOfFinOrder_of_isIntegral (hπ rfl))
      have hvπ : v.valuation K π = 1 := (v.valuation K).map_eq_one_of_pow_eq_one ht.ne' hπt
      have hvπ₀ : v.valuation K π₀ = 1 :=
        (v.valuation K).map_eq_one_of_pow_eq_one (mul_ne_zero hm ht.ne') <| by
          rw [pow_mul, hpow, pow_right_comm, hπt, one_pow]
      rw [hvπ, hvπ₀, one_pow, one_pow]
    -- For the base `p` the common power has the weights `b * m * n` and `a * k * n`.
    have hbm : b * m = a * k := by
      have hweight {c : ℕ} {x : K} (hc : c ≠ 0) (hx : IsPrimeWeilNumber (p ^ c) n x) (j : ℕ) :
          IsWeilNumber (p : ℝ) ((c * j : ℕ) * n) (x ^ j) := by
        rw [← isWeilNumber_pow_iff hc (Nat.cast_nonneg p), ← pow_mul', ← Nat.cast_pow]
        exact hx.isWeilNumber.pow (c * j)
      have hπk := hweight ha h k
      rw [← hpow] at hπk
      exact_mod_cast mul_right_cancel₀ hn ((hweight hb h₀ m).unique hπk)
    refine (pow_left_inj₀ zero_le zero_le hm).mp ?_
    calc
      _ = v.valuation K (π₀ ^ m) ^ a := by rw [map_pow, pow_right_comm]
      _ = v.valuation K π ^ (a * k) := by rw [hpow, map_pow, pow_right_comm, pow_mul]
      _ = (v.valuation K π ^ b) ^ m := by rw [← hbm, pow_mul]
  · obtain ⟨t, ht, hpow⟩ := h.exists_pow_mul_eq_pow_mul_of_forall_valuation_pow_eq h₀ hv
    exact ⟨a * t, b * t, mul_ne_zero ha ht.ne', mul_ne_zero hb ht.ne', hpow⟩

end IsPrimeWeilNumber

end TauCeti
