/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Logarithmic budget for odd classes in theta-lift denominators

The odd-class construction supplies an integer whose prime valuations bound the normalized
local odd-class lengths. This module assumes its size estimate `o ≤ 2 ^ (4 * (N + t + 3) ^ 27) * h`,
where `N` is a cyclotomic level containing the host, `t` bounds the Tate weights, and `h` is the
class number. We use this estimate to bound the logarithmically weighted sum of prime valuations
in the projection denominator budget.

The exponent and size bound are those of `New.Selmer.isNegligible_padicValNat_oddClassBound`
in `New/Congruences/FitTwistsExist.lean` of [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
(revision `72fead1`).
-/

public section

namespace TauCeti.OneSidedBound

open Real

/-- Under the stated bounds on `x`, `N`, `t`, `log h`, and `o`, the logarithmically weighted sum
of the prime valuations of `o` over any finite set of primes is at most `x ^ 2000`.
Here `N` is the cyclotomic level, `t` bounds the Tate weights, and `h` is the class number.
No cohomological properties of `o` are needed. -/
theorem sum_padicValNat_oddClassBound_mul_log_le {S : Finset Nat.Primes}
    {x : ℝ} {N t h o : ℕ} (hx : 2 ≤ x) (hN : (N : ℝ) ≤ x ^ 13)
    (ht : (t : ℝ) ≤ 15 * x ^ 5) (hh : log h ≤ x ^ 30)
    (ho : o ≤ 2 ^ (4 * (N + t + 3) ^ 27) * h) :
    ∑ p ∈ S, (padicValNat p.val o : ℝ) * log p.val ≤ x ^ 2000 := by
  have hx₁ : 1 ≤ x := by linarith
  obtain rfl | ho₀ := o.eq_zero_or_pos
  · simpa [Nat.padicValNat_def, multiplicity_zero_right] using
      (pow_nonneg (zero_le_one.trans hx₁) 2000)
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
    _ = ∑ p ∈ S.map (Function.Embedding.subtype Nat.Prime), (o.factorization p : ℝ) * log p := by
      refine Eq.trans ?_ (Finset.sum_map S (Function.Embedding.subtype Nat.Prime)
        (fun p ↦ (o.factorization p : ℝ) * log p)).symm
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Nat.padicValNat_def, Nat.multiplicity_eq_factorization p.property]
      exact congrArg (fun q : ℕ ↦ (o.factorization q : ℝ) * log q)
        (Function.Embedding.subtype_apply (p := Nat.Prime) p).symm
    _ ≤ ∑ p ∈ S.map (Function.Embedding.subtype Nat.Prime) ∪ o.factorization.support,
        (o.factorization p : ℝ) * log p :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun p _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg p)
    _ = log o := by
      rw [log_nat_eq_sum_factorization, Finsupp.sum_of_support_subset _ Finset.subset_union_right _
        (by simp)]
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
