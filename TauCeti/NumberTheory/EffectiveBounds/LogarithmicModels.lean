/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.EffectiveBounds.CentralBinomialRank
public import TauCeti.NumberTheory.EffectiveBounds.SmallModel

/-!
# Logarithmic coefficient bounds for small models

In Couveignes's construction, choosing both the number of variables and the degree to be the
least central-binomial rank of the field degree `n` bounds the monomial count by `16 n log n`
for `n ≥ 73`. In this range the explicit coefficient bound is at most `(n δ) ^ (45 log n)`
for `δ ≥ 1`, where `δ` is the root discriminant. Together these estimates let one use a single
coefficient box for fields of the same degree with a common discriminant cutoff.

## References

* J.-M. Couveignes, *Enumerating number fields*, Ann. of Math. 192 (2020), 487–497, §4,
  pp. 495–496.
-/

public section

namespace TauCeti.NumberField

open Real

private theorem modelCoefficientBase_mem_Icc {n : ℕ} (hn : 73 ≤ n) :
    (n : ℝ) ^ 2 * Nat.centralBinomialRank n * (Nat.centralBinomialRank n + 1) ∈
      Set.Icc 1 ((n : ℝ) ^ 6) := by
  set r := Nat.centralBinomialRank n
  have hn' : (73 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : (r : ℝ) ≤ 3 * log n := Nat.centralBinomialRank_le_three_mul_log hn
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_of_lt (Nat.centralBinomialRank_pos n)
  have hrn : (r : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by
    nlinarith [log_le_self (by positivity : 0 ≤ (n : ℝ)),
      mul_nonneg (by positivity : 0 ≤ (n : ℝ)) (by linarith : 0 ≤ (n : ℝ) - 4)]
  constructor
  · exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hr1) (by linarith)
  · calc (n : ℝ) ^ 2 * r * (r + 1) ≤ (n : ℝ) ^ 2 * n ^ 2 * n ^ 2 := by (gcongr; linarith)
      _ = _ := by ring

/-- Couveignes's explicit coefficient bound is at most `(n δ) ^ (45 log n)` when the variable
count and degree are both the least central-binomial rank of `n`, for `n ≥ 73` and `δ ≥ 1`. -/
theorem explicitCoefficientBound_centralBinomialRank_le {n : ℕ} (hn : 73 ≤ n) {δ : ℝ}
    (hδ : 1 ≤ δ) :
    explicitCoefficientBound n (Nat.centralBinomialRank n) (Nat.centralBinomialRank n) δ ≤
      ((n : ℝ) * δ) ^ (45 * log n) := by
  set r := Nat.centralBinomialRank n
  set M := r.centralBinom with hMdef
  set ℓ := M - n with hℓdef
  set B : ℝ := (n : ℝ) ^ 2 * r * (r + 1) with hBdef
  have hn' : (73 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hδ0 : 0 < δ := by linarith
  have hr : (r : ℝ) ≤ 3 * log n := Nat.centralBinomialRank_le_three_mul_log hn
  have hr5 : (5 : ℝ) ≤ r := by exact_mod_cast Nat.five_le_centralBinomialRank_iff.mpr (by omega)
  have hlog : 1 ≤ log n := by linarith
  have hℓpos : 0 < ℓ := by
    have h : n * (r + 1) ≤ M := Nat.mul_add_one_le_centralBinom_centralBinomialRank n
    have hnr : 0 < n * r := Nat.mul_pos (by omega) (Nat.centralBinomialRank_pos n)
    rw [Nat.mul_add_one] at h
    omega
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓpos
  have hℓM : (ℓ : ℝ) ≤ M := by exact_mod_cast Nat.sub_le M n
  have hM : (M : ℝ) ≤ 16 * n * log n := Nat.centralBinom_centralBinomialRank_le_mul_log hn
  have hM0 := hℓ0.trans_le hℓM
  have hMpow : (M : ℝ) ≤ (n : ℝ) ^ 3 := by
    calc (M : ℝ) ≤ 16 * n * log n := hM
      _ ≤ (n : ℝ) * n * n := by gcongr <;> linarith [log_le_self hn0.le]
      _ = (n : ℝ) ^ 3 := by ring
  have hMlog : log M ≤ 3 * log n := by
    simpa only [log_pow, Nat.cast_ofNat] using log_le_log hM0 hMpow
  have hℓexp : (ℓ : ℝ) / (2 * n) ≤ 8 * log n := by
    apply (div_le_iff₀ (by positivity)).2
    linarith only [hℓM.trans hM]
  obtain ⟨hbase1, hbase⟩ := modelCoefficientBase_mem_Icc hn
  have hbase0 : 0 < B := zero_lt_one.trans_le hbase1
  have hbaselog : log B ≤ 6 * log n := by
    simpa only [log_pow, Nat.cast_ofNat] using log_le_log hbase0 hbase
  have hbaselog0 : 0 ≤ log B := log_nonneg hbase1
  have hδlog := log_nonneg hδ
  -- The four factors contribute separately to the logarithm of the coefficient bound.
  rw [← log_le_log_iff (explicitCoefficientBound_pos (by omega) r r hδ0) (by positivity)]
  rw [explicitCoefficientBound_def, ← two_mul, ← Nat.centralBinom_eq_two_mul_choose,
    ← hMdef, ← hℓdef, ← hBdef]
  simp (disch := positivity) only [log_mul, log_rpow, log_sqrt, log_pow, Nat.cast_mul,
    Nat.cast_ofNat]
  calc _ ≤ (8 * log n) * (3 * log n) + (3 * log n) / 2 +
        (3 * log n) * (6 * log n) + (2 * (3 * log n)) * log δ := by
          gcongr
          exact (log_le_log hℓ0 hℓM).trans hMlog
    _ ≤ 45 * log n * (log n + log δ) := by
      have hlog0 : 0 ≤ log n := by linarith
      nlinarith [mul_nonneg hδlog hlog0, mul_nonneg hlog0 (sub_nonneg.mpr hlog)]
    _ = _ := by ring

end TauCeti.NumberField
