/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal

/-!
# Tails of `p`-series bounded by an integral

For `p > 1` and a natural number `N ≥ 1`, comparison with the integral of `x ^ (-p)` over
`(N, ∞)` gives `∑_{n > N} n ^ (-p) ≤ N ^ (1 - p) / (p - 1)`, with an explicit constant. Summing
over both signs gives `∑_{|k| > N} |k| ^ (-p) ≤ 2 N ^ (1 - p) / (p - 1)` over the integers.

## Main results

* `TauCeti.tsum_natCast_add_rpow_neg_le`: `∑' n : ℕ, (n + N + 1) ^ (-p) ≤ N ^ (1 - p) / (p - 1)`.
* `TauCeti.tsum_abs_int_rpow_neg_le`: the sum of `|k| ^ (-p)` over the integers `k` outside
  `[-N, N]` is at most `2 * N ^ (1 - p) / (p - 1)`.

Both are stated for `1 ≤ p`; at `p = 1` the series diverges and both sides are `0`, by the
conventions for a sum that does not converge and for division by `0`.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- **The tail of a `p`-series is bounded by an integral.** For `1 ≤ p` and `N ≥ 1`,
`∑_{n > N} n ^ (-p) ≤ N ^ (1 - p) / (p - 1)`, the integral of `x ^ (-p)` over `(N, ∞)`. -/
theorem tsum_natCast_add_rpow_neg_le {p : ℝ} (hp : 1 ≤ p) {N : ℕ} (hN : 0 < N) :
    ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-p) ≤ (N : ℝ) ^ (1 - p) / (p - 1) := by
  rcases hp.eq_or_lt with rfl | hp
  · -- The harmonic series diverges, so both sides are `0`.
    rw [tsum_eq_zero_of_not_summable fun h ↦ (Real.summable_nat_rpow (p := -1)).not.2
      (lt_irrefl _) ((summable_nat_add_iff (N + 1)).1 (by simpa only [add_assoc] using h))]
    simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h := AntitoneOn.tsum_comp_add_le_integral (f := fun x : ℝ ↦ x ^ (-p)) N
    (fun x hx y _ hxy ↦ Real.rpow_le_rpow_of_nonpos (hN'.trans_le hx) hxy (by linarith))
    (integrableOn_Ioi_rpow_of_lt (by linarith) hN')
    (fun t ht ↦ Real.rpow_nonneg (hN'.le.trans ht.le) _)
  rw [integral_Ioi_rpow_of_lt (by linarith) hN'] at h
  refine h.trans_eq ?_
  rw [show 1 - p = -p + 1 by ring, show p - 1 = -(-p + 1) by ring, div_neg, neg_div]

/-- **The two-sided tail of a `p`-series over the integers.** For `1 ≤ p` and `N ≥ 1`,
`∑_{|k| > N} |k| ^ (-p) ≤ 2 * N ^ (1 - p) / (p - 1)`. The sum counts both signs of `k`, hence
the factor `2`. -/
theorem tsum_abs_int_rpow_neg_le {p : ℝ} (hp : 1 ≤ p) {N : ℕ} (hN : 0 < N) :
    ∑' k : {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) N}, |(k : ℝ)| ^ (-p) ≤
      2 * (N : ℝ) ^ (1 - p) / (p - 1) := by
  rcases hp.eq_or_lt with rfl | hp
  · -- The harmonic series diverges, so both sides are `0`.
    rw [tsum_eq_zero_of_not_summable fun h ↦ (Real.summable_nat_rpow (p := -1)).not.2
      (lt_irrefl _) ?_]
    · simp
    · have hZ : Summable fun k : ℤ ↦ |(k : ℝ)| ^ (-1 : ℝ) :=
        (Finset.summable_compl_iff (f := fun k : ℤ ↦ |(k : ℝ)| ^ (-1 : ℝ)) _).1 h
      exact (hZ.comp_injective Nat.cast_injective).congr fun n ↦ by
        rw [Function.comp_apply, Int.cast_natCast, abs_of_nonneg n.cast_nonneg]
  -- Extend the summand by `0` to an even function `F` on `ℤ`.
  let F : ℤ → ℝ :=
    {k : ℤ | k ∉ Finset.Icc (-(N : ℤ)) N}.indicator fun k ↦ |(k : ℝ)| ^ (-p)
  have hF : Summable F := (Real.summable_abs_int_rpow hp).indicator _
  have heven : F.Even := fun k ↦ by
    have hk : -k ∈ Finset.Icc (-(N : ℤ)) N ↔ k ∈ Finset.Icc (-(N : ℤ)) N := by
      simp only [Finset.mem_Icc]
      omega
    simp only [F, Set.indicator_apply, Set.mem_ofPred_eq, hk, Int.cast_neg, abs_neg]
  have h0 : F 0 = 0 := Set.indicator_of_notMem (by simp) _
  have hshift (n : ℕ) : F ((n + N : ℕ) + 1 : ℕ) = ((n + N + 1 : ℕ) : ℝ) ^ (-p) := by
    have hn : (((n + N : ℕ) + 1 : ℕ) : ℤ) ∈ {k : ℤ | k ∉ Finset.Icc (-(N : ℤ)) N} := by
      simp only [Set.mem_ofPred_eq, Finset.mem_Icc]
      omega
    refine (Set.indicator_of_mem hn _).trans ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  have hzero : ∀ i ∈ Finset.range N, F ((i + 1 : ℕ) : ℤ) = 0 := fun i hi ↦
    Set.indicator_of_notMem (by
      have := Finset.mem_range.1 hi
      simp only [Set.mem_ofPred_eq, Finset.mem_Icc, not_not]
      omega) _
  have hsucc : Summable fun n : ℕ ↦ F ((n + 1 : ℕ) : ℤ) :=
    hF.comp_injective fun a b h ↦ by simpa using h
  have hpnat : ∑' n : ℕ+, F n = ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-p) := by
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ F n), ← hsucc.sum_add_tsum_nat_add N,
      Finset.sum_eq_zero hzero, zero_add]
    exact tsum_congr hshift
  -- The subtype `{k // k ∉ s}` is the coercion of the set `{k | k ∉ s}` to a type.
  have hsub : ∑' k : {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) N}, |(k : ℝ)| ^ (-p) = ∑' k, F k :=
    tsum_subtype {k : ℤ | k ∉ Finset.Icc (-(N : ℤ)) N} fun k ↦ |(k : ℝ)| ^ (-p)
  rw [hsub, tsum_int_eq_zero_add_two_mul_tsum_pnat heven hF, h0, zero_add, hpnat, two_nsmul,
    mul_div_assoc, two_mul]
  exact add_le_add (tsum_natCast_add_rpow_neg_le hp.le hN) (tsum_natCast_add_rpow_neg_le hp.le hN)

end TauCeti
