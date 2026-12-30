/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.MeanInequalities

/-!
# Strict series comparison from Young's inequality

Let `p > 1` and let `a`, `b` be distinct nonnegative real sequences with summable `p`-th
powers of `a`. If each partial sum of `b ^ p` is at most the corresponding partial sum of
`a * b ^ (p - 1)`, then the `p`-th powers of `b` are summable and their sum is strictly less
than that of the `p`-th powers of `a`. This is
`Real.summable_rpow_and_tsum_lt_of_sum_range_le_mul_rpow`, used in the strict Hardy inequality
for series. The weighted version below allows zero weights.
-/

public section

open Finset

namespace Real

/-- Let `p > 1` and let `a` and `b` be distinct nonnegative sequences with summable `p`-th powers
of `a`. If each partial sum of `b ^ p` is bounded by the corresponding sum of `a * b ^ (p - 1)`,
then the `p`-th powers of `b` are summable and their sum is strictly less than that of `a`. -/
theorem summable_rpow_and_tsum_lt_of_sum_range_le_mul_rpow {p : ℝ} (hp : 1 < p)
    {a b : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hsa : Summable (fun n ↦ a n ^ p))
    (hne : a ≠ b)
    (h : ∀ N, ∑ n ∈ range N, b n ^ p ≤ ∑ n ∈ range N, a n * b n ^ (p - 1)) :
    Summable (fun n ↦ b n ^ p) ∧ (∑' n, b n ^ p) < ∑' n, a n ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hpow (n : ℕ) : (b n ^ (p - 1)) ^ (p / (p - 1)) = b n ^ p := by
    rw [← Real.rpow_mul (hb n), mul_div_cancel₀ p hp1.ne']
  have hdiv (x y : ℝ) : p * (x / p + y / (p / (p - 1))) = x + (p - 1) * y := by
    field_simp
  have hy (n : ℕ) : p * (a n * b n ^ (p - 1)) ≤ a n ^ p + (p - 1) * b n ^ p := by
    have hh := Real.young_inequality_of_nonneg (ha n) (Real.rpow_nonneg (hb n) (p - 1)) hpq
    simpa only [hpow, hdiv] using mul_le_mul_of_nonneg_left hh hp0.le
  have hsb : Summable (fun n ↦ b n ^ p) := by
    refine summable_of_sum_range_le (fun n ↦ Real.rpow_nonneg (hb n) _) (c := ∑' n, a n ^ p)
      fun N ↦ ?_
    have hN := sum_le_sum (s := range N) fun n _ ↦ hy n
    simp only [← mul_sum, sum_add_distrib] at hN
    linarith [hsa.sum_le_tsum (range N) (fun n _ ↦ Real.rpow_nonneg (ha n) _),
      mul_le_mul_of_nonneg_left (h N) hp0.le]
  have hsr : Summable (fun n ↦ a n ^ p + (p - 1) * b n ^ p) :=
    hsa.add (hsb.mul_left _)
  have hsl : Summable (fun n ↦ p * (a n * b n ^ (p - 1))) :=
    Summable.of_nonneg_of_le (fun n ↦
      mul_nonneg hp0.le (mul_nonneg (ha n) (Real.rpow_nonneg (hb n) _))) hy hsr
  obtain ⟨m, hm⟩ : ∃ n, a n ≠ b n := Function.ne_iff.mp hne
  have hym : p * (a m * b m ^ (p - 1)) < a m ^ p + (p - 1) * b m ^ p := by
    refine lt_of_le_of_ne (hy m) fun he ↦ hm ?_
    rw [← hdiv, ← hpow m] at he
    have he' : a m ^ p = b m ^ p := by
      rw [← hpow m]
      exact (Real.young_inequality_eq_iff_of_nonneg (ha m)
        (Real.rpow_nonneg (hb m) _) hpq).mp (mul_left_cancel₀ hp0.ne' he)
    exact (Real.rpow_left_inj (ha m) (hb m) hp0.ne').mp he'
  have hlt := hsl.tsum_lt_tsum hy hym hsr
  have hle : p * (∑' n, b n ^ p) ≤ ∑' n, p * (a n * b n ^ (p - 1)) :=
    le_of_tendsto_of_tendsto (hsb.hasSum.tendsto_sum_nat.const_mul p)
      hsl.hasSum.tendsto_sum_nat
      (Filter.Eventually.of_forall fun N ↦ by
        simp only [← mul_sum]
        exact mul_le_mul_of_nonneg_left (h N) hp0.le)
  simp only [hsa.tsum_add (hsb.mul_left _), tsum_mul_left] at hlt hle
  exact ⟨hsb, by linarith⟩

/-- Weighted strict comparison by Young's inequality.
For `p > 1` and nonnegative sequences with summable
`w a^p`, suppose the partial sums of `w b^p` are bounded by those of `w a b^(p-1)`. If `a` and `b`
differ at a positive weight, the weighted sum of `b^p` is finite and strictly smaller than
that of `a^p`. -/
theorem summable_mul_rpow_and_tsum_lt_of_sum_range_le_mul_rpow {p : ℝ} (hp : 1 < p)
    {w a b : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hsa : Summable (fun n ↦ w n * a n ^ p))
    (hne : ∃ n, 0 < w n ∧ a n ≠ b n)
    (h : ∀ N, ∑ n ∈ range N, w n * b n ^ p ≤ ∑ n ∈ range N, w n * a n * b n ^ (p - 1)) :
    Summable (fun n ↦ w n * b n ^ p) ∧ (∑' n, w n * b n ^ p) < ∑' n, w n * a n ^ p := by
  let r (n : ℕ) := w n ^ p⁻¹
  have hr (n : ℕ) : 0 ≤ r n := rpow_nonneg (hw n) _
  have hrp (n : ℕ) : r n ^ p = w n := rpow_inv_rpow (hw n) (zero_lt_one.trans hp).ne'
  have hpow (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : (r n * x) ^ p = w n * x ^ p := by
    rw [mul_rpow (hr n) hx, hrp]
  have hprod (n : ℕ) : r n * a n * (r n * b n) ^ (p - 1) = w n * a n * b n ^ (p - 1) := by
    have he : r n * r n ^ (p - 1) = w n := by
      rw [mul_comm, ← rpow_add_one' (hr n) (by linarith), sub_add_cancel, hrp]
    rw [mul_rpow (hr n) (hb n), mul_mul_mul_comm, he, mul_assoc]
  have hdiff : (fun n ↦ r n * a n) ≠ fun n ↦ r n * b n := by
    obtain ⟨n, hn, hne⟩ := hne
    exact Function.ne_iff.mpr ⟨n, fun he ↦ hne (mul_left_cancel₀ (rpow_pos_of_pos hn p⁻¹).ne' he)⟩
  have hs := summable_rpow_and_tsum_lt_of_sum_range_le_mul_rpow hp
    (fun n ↦ mul_nonneg (hr n) (ha n)) (fun n ↦ mul_nonneg (hr n) (hb n))
    (by simpa only [hpow _ (ha _)] using hsa) hdiff
    (fun N ↦ by simpa only [hpow _ (hb _), hprod] using h N)
  simpa only [hpow _ (ha _), hpow _ (hb _)] using hs

end Real
