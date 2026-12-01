/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Log.Interval
import TauCeti.Analysis.SumIntegralComparisons

/-!
# Finite sums of shifted logarithmic powers

`TauCeti.sum_Ioc_log_div_add_pow_div_le` bounds the sum of
`(log (x / d) + a)^k / d` over positive integers `d ≤ x` for `x ≥ 1` and `a ≥ 0`.
Taking `a = k` supplies the logarithmic estimate in the Nicolas–Tenenbaum bound for summatory
ordered divisor functions. The estimate uses `AntitoneOn.sum_Ioc_le_integral` and
`TauCeti.integral_log_div_add_pow_div`, which follows from Mathlib's
`intervalIntegral.integral_comp_mul_deriv` and `integral_pow`.
-/

public section

namespace TauCeti
open Finset

/-- For `x ≥ 1` and `a ≥ 0`, the sum of `(log (x / d) + a)^k / d` over positive integers
`d ≤ x` is at most `(log x + a + 1)^(k + 1) / (k + 1)`. The case `a = k` supplies the
logarithmic estimate for the Nicolas–Tenenbaum bound in Bordellès (2002), equation (1.2). -/
theorem sum_Ioc_log_div_add_pow_div_le (k : ℕ) {x a : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a) :
    (∑ d ∈ Ioc 0 ⌊x⌋₊, (Real.log (x / d) + a) ^ k / d) ≤
      (Real.log x + a + 1) ^ (k + 1) / (k + 1 : ℕ) := by
  let f (t : ℝ) := (Real.log (x / t) + a) ^ k / t
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hN : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hx)
  have hN₁ : (1 : ℝ) ≤ ⌊x⌋₊ := Nat.one_le_cast.mpr hN
  have hNx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx₀.le
  have hbase {t : ℝ} (ht₀ : 0 < t) (ht : t ≤ x) : 0 ≤ Real.log (x / t) + a :=
    add_nonneg (Real.log_nonneg ((le_div_iff₀ ht₀).2 (by simpa only [one_mul] using ht))) ha
  have hanti : AntitoneOn f (Set.Icc ((1 : ℕ) : ℝ) (⌊x⌋₊ : ℝ)) := by
    intro u hu v hv huv
    have hu₀ : 0 < u := zero_lt_one.trans_le (by simpa only [Nat.cast_one] using hu.1)
    have hv₀ := hu₀.trans_le huv
    have hu₁ := hbase hu₀ (hu.2.trans hNx)
    have hv₁ := hbase hv₀ (hv.2.trans hNx)
    dsimp only [f]
    gcongr
  have hsum := hanti.sum_Ioc_le_integral hN
  rw [Nat.cast_one] at hsum
  let P (t : ℝ) := (Real.log (x / t) + a) ^ (k + 1) / (k + 1 : ℕ)
  have hN₀ : (0 : ℝ) < ⌊x⌋₊ := zero_lt_one.trans_le hN₁
  have hint : (∫ t in (1 : ℝ)..(⌊x⌋₊ : ℝ), f t) = P 1 - P ⌊x⌋₊ :=
    integral_log_div_add_pow_div k hx₀.ne'
      (fun h ↦ (not_le_of_gt (lt_min zero_lt_one hN₀)) h.1)
  have hP : 0 ≤ P ⌊x⌋₊ := div_nonneg (pow_nonneg (hbase hN₀ hNx) _) (by positivity)
  have hlog : 0 ≤ Real.log x + a := add_nonneg (Real.log_nonneg hx) ha
  have hpow := pow_add_mul_le_add_pow (b := 1) hlog (by positivity) (k + 1)
  rw [← insert_Ioc_add_one_left_eq_Ioc (a := 0) hN, zero_add, sum_insert (by simp), Nat.cast_one]
  calc
    _ ≤ f 1 + (P 1 - P ⌊x⌋₊) := hint ▸ add_le_add_right hsum _
    _ ≤ f 1 + P 1 := by linarith only [hP]
    _ = (Real.log x + a) ^ k + (Real.log x + a) ^ (k + 1) / (k + 1 : ℕ) := by
      simp only [f, P, div_one]
    _ ≤ _ := by
      rw [add_div' _ _ _ (by positivity), div_le_div_iff_of_pos_right (by positivity)]
      simp only [Nat.add_sub_cancel, mul_one] at hpow
      nlinarith only [hpow]

end TauCeti
