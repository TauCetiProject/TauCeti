/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicVal.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Log.ProdPowDvd
import TauCeti.RingTheory.Coprime.Lemmas

/-!
# Logarithmic budget for odd classes in theta-lift denominators

An integer simultaneously bounding the local odd class lengths has size at most
`2 ^ (4 * (N + t + 3) ^ 27) * h`, where `N` is a cyclotomic level containing the host,
`t` bounds the Tate weights, and `h` is the class number. This size estimate pays for the
logarithmically weighted sum of its prime valuations in the projection denominator budget.

The exponent and size bound are those of `New.Selmer.isNegligible_padicValNat_oddClassBound`
in `New/Congruences/FitTwistsExist.lean` of [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
(revision `72fead1`).
-/

public section

namespace TauCeti.OneSidedBound

open Real

/-- A common odd-class bound `o` costs at most `x ^ 2000` in the logarithmic prime budget.
Here `N` is the cyclotomic level, `t` bounds the Tate weights, and `h` is the class number.
No cohomological properties of `o` are needed for this size estimate. -/
theorem sum_padicValNat_oddClassBound_mul_log_le {S : Finset Nat.Primes}
    {x : ℝ} {N t h o : ℕ} (hx : 2 ≤ x) (hN : (N : ℝ) ≤ x ^ 13)
    (ht : (t : ℝ) ≤ 15 * x ^ 5) (hh : log h ≤ x ^ 30)
    (ho : o ≤ 2 ^ (4 * (N + t + 3) ^ 27) * h) :
    ∑ p ∈ S, (padicValNat p.val o : ℝ) * log p.val ≤ x ^ 2000 := by
  have hx₁ : 1 ≤ x := by linarith
  obtain rfl | ho₀ := o.eq_zero_or_pos
  · simpa [Nat.padicValNat_def, multiplicity_zero_right] using
      (pow_nonneg (zero_le_one.trans hx₁) 2000)
  let e : Nat.Primes ↪ ℕ := ⟨Subtype.val, Nat.Primes.coe_nat_injective⟩
  have he (p : Nat.Primes) : e p = p.val := rfl
  have hlog := Int.sum_mul_log_le_log_abs (P := S.map e) (fun p ↦ padicValNat p o)
    (z := (o : ℤ)) (by exact_mod_cast ho₀.ne')
    ((S.map e).prod_primes_pow_dvd
      (fun p hp ↦ by obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp; exact q.property) _
      (fun p _ ↦ by simpa only [Nat.padicValNat_def] using
        (natCast_pow_multiplicity_dvd (R := ℤ) p o)))
  have hh₀ : h ≠ 0 := fun hzero ↦ ho₀.not_ge (by simpa [hzero] using ho)
  have hsmall : 18 * x ^ 5 ≤ x ^ 13 := by
    have hpow : (18 : ℝ) ≤ x ^ 8 := by
      exact (by norm_num : (18 : ℝ) ≤ 2 ^ 8).trans (pow_le_pow_left₀ (by norm_num) hx 8)
    simpa only [← pow_add] using mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ x ^ 5)
  have hn : (N : ℝ) + t + 3 ≤ x ^ 14 := by
    rw [pow_succ]
    have hone : 1 ≤ x ^ 5 := one_le_pow₀ hx₁
    nlinarith only [hN, ht, hsmall, hone, mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ x ^ 13)]
  have hpow : 4 * ((N : ℝ) + t + 3) ^ 27 ≤ x ^ 380 := by
    calc
      _ ≤ 4 * (x ^ 14) ^ 27 := by gcongr
      _ ≤ x ^ 2 * (x ^ 14) ^ 27 := by
        have hfour := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx 2
        norm_num at hfour
        exact mul_le_mul_of_nonneg_right hfour (by positivity)
      _ = _ := by rw [← pow_mul, ← pow_add]
  calc
    _ ≤ log o := by
      simpa only [Finset.sum_map, he, Int.cast_natCast,
        abs_of_nonneg (Nat.cast_nonneg o : (0 : ℝ) ≤ o)] using hlog
    _ ≤ log ((2 : ℝ) ^ (4 * (N + t + 3) ^ 27) * h) :=
      log_le_log (by exact_mod_cast ho₀) (by exact_mod_cast ho)
    _ ≤ x ^ 380 + x ^ 30 := by
      rw [log_mul (by positivity) (Nat.cast_ne_zero.mpr hh₀), log_pow]
      push_cast
      have htwo : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith only [mul_le_mul_of_nonneg_left htwo
        (by positivity : 0 ≤ 4 * ((N : ℝ) + t + 3) ^ 27), hpow, hh]
    _ ≤ x ^ 381 := by
      rw [pow_succ]
      linarith only [pow_le_pow_right₀ hx₁ (by decide : 30 ≤ 380),
        mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ x ^ 380)]
    _ ≤ x ^ 2000 := pow_le_pow_right₀ hx₁ (by decide)

end TauCeti.OneSidedBound
