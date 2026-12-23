/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Pow.Geometric
import Mathlib.Data.Nat.Choose.Bounds
import TauCeti.Data.Nat.Factorial.Basic

/-!
# Real powers of factorial products

The product of the powers `s` of `i!` and `(n - i)!` is bounded by the power `s` of `n!`, up to
a geometric factor. The estimate holds for every real `s`, including negative exponents,
because the intervening binomial coefficient lies between `1` and `2 ^ n`.
For nonnegative exponents we also bound the power of a factorial by a product of two
factorial powers and give a sharper product estimate using `i + 1 ≤ n.choose i` for `i < n`.
-/

public section

open scoped Nat

namespace Real

/-- For `i ≤ n`, the product of the powers `s` of `i !` and `(n - i)!` is at most
`(2 ^ |s|) ^ n` times the power `s` of `n !`. -/
theorem factorial_rpow_mul_factorial_rpow_le {i n : ℕ} (hi : i ≤ n) (s : ℝ) :
    (i ! : ℝ) ^ s * ((n - i)! : ℝ) ^ s ≤ ((2 : ℝ) ^ |s|) ^ n * (n ! : ℝ) ^ s := by
  have hc₁ : (1 : ℝ) ≤ n.choose i := by exact_mod_cast Nat.choose_pos hi
  have hc₂ : (n.choose i : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.choose_le_two_pow n i
  have hn : (n ! : ℝ) = n.choose i * (i ! * (n - i)!) := by
    rw [← mul_assoc]
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hi).symm
  have h := Real.rpow_le_two_rpow_abs_pow hc₁ hc₂ (-s)
  rw [abs_neg, Real.rpow_neg (by positivity)] at h
  rw [hn, Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by positivity)
    (by positivity), ← mul_assoc]
  refine le_mul_of_one_le_left (by positivity) ?_
  have hpos : (0 : ℝ) < (n.choose i : ℝ) ^ s := by positivity
  calc (1 : ℝ) = ((n.choose i : ℝ) ^ s)⁻¹ * (n.choose i : ℝ) ^ s := (inv_mul_cancel₀ hpos.ne').symm
    _ ≤ ((2 : ℝ) ^ |s|) ^ n * (n.choose i : ℝ) ^ s := by gcongr

variable {s : ℝ}

/-- For `k ≤ i < n`, the binomial coefficient `n.choose i` absorbs the extra factor `k + 1`. -/
theorem succ_factorial_rpow_mul_le (hs : 0 ≤ s) {k i n : ℕ} (hki : k ≤ i) (hin : i < n) :
    ((k + 1)! : ℝ) ^ s * (i ! : ℝ) ^ s * ((n - i)! : ℝ) ^ s ≤ (k ! : ℝ) ^ s * (n ! : ℝ) ^ s := by
  have h : (k + 1)! * i ! * (n - i)! ≤ k ! * n ! := by
    have hc : k + 1 ≤ n.choose i :=
      (Nat.succ_le_succ hki).trans ((Nat.choose_succ_self_right i).symm.trans_le
        (Nat.choose_le_choose i hin))
    calc (k + 1)! * i ! * (n - i)! = k ! * ((k + 1) * i ! * (n - i)!) := by
          rw [Nat.factorial_succ]; ring
      _ ≤ k ! * (n.choose i * i ! * (n - i)!) := by gcongr
      _ = k ! * n ! := by rw [Nat.choose_mul_factorial_mul_factorial hin.le]
  rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by positivity)
    (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) hs

/-- The factorials of `m` and `N` control that of `k ≤ m + N`. -/
theorem factorial_rpow_le (hs : 0 ≤ s) {m k N : ℕ} (hN : k - m ≤ N) :
    (k ! : ℝ) ^ s ≤ (2 ^ s) ^ k * (m ! : ℝ) ^ s * (N ! : ℝ) ^ s := by
  have h : k ! ≤ 2 ^ k * m ! * N ! := by
    rcases le_total m k with hmk | hkm
    · have hsplit := Nat.factorial_add_le_two_pow_mul_factorial_mul_factorial m (k - m)
      rw [Nat.add_sub_of_le hmk] at hsplit
      exact hsplit.trans (Nat.mul_le_mul_left _ (Nat.factorial_le hN))
    · calc k ! ≤ 1 * m ! * 1 := by simpa using Nat.factorial_le hkm
        _ ≤ 2 ^ k * m ! * N ! := by
          gcongr
          exacts [Nat.one_le_two_pow, N.factorial_pos]
  rw [Real.rpow_pow_comm zero_le_two, ← Real.mul_rpow (by positivity) (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) hs

end Real
