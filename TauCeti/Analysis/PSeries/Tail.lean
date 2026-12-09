/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import TauCeti.Analysis.MeanInequalities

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

`TauCeti.sq_tsum_compl_Icc_le` combines the two-sided tail bound with weighted Cauchy–Schwarz
to control the square of a sequence tail by its power-weighted sum of squares in `ℝ≥0∞`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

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
  have hexp : 1 - p = -p + 1 := by ring
  have hden : p - 1 = -(-p + 1) := by ring
  rw [hexp, hden, div_neg, neg_div]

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

/-- The square of a sum over the integers outside `[-N, N]` is bounded by the weighted sum of
squares with the weights `|k| ^ (2 m)`, for `m > 1 / 2` and `N ≥ 1`: the Cauchy–Schwarz
inequality and the tail bound `∑_{|k| > N} |k| ^ (-2 m) ≤ 2 N ^ (1 - 2 m) / (2 m - 1)`. -/
theorem sq_tsum_compl_Icc_le (a : ℤ → ℝ≥0∞) {m : ℝ} (hm : 1 / 2 < m) {N : ℕ}
    (hN : 1 ≤ N) :
    (∑' k : {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) N}, a k) ^ 2 ≤
      ENNReal.ofReal (2 / (2 * m - 1) * (N : ℝ) ^ (1 - 2 * m)) *
        ∑' k : ℤ, ENNReal.ofReal (|(k : ℝ)| ^ (2 * m)) * a k ^ 2 := by
  have hpos (k : {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) N}) : 0 < |((k : ℤ) : ℝ)| ^ (2 * m) := by
    refine Real.rpow_pos_of_pos (abs_pos.2 (Int.cast_ne_zero.2 fun h0 ↦ k.property ?_)) _
    rw [h0, Finset.mem_Icc]
    omega
  refine (ENNReal.sq_tsum_le_tsum_inv_mul_tsum_mul_sq
    (ι := {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) N}) (fun k ↦ a k)
    (fun k ↦ ENNReal.ofReal (|((k : ℤ) : ℝ)| ^ (2 * m)))
    (fun k ↦ (ENNReal.ofReal_pos.2 (hpos k)).ne') fun k ↦ ENNReal.ofReal_ne_top).trans ?_
  gcongr
  · have hs : Summable fun k : {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) N} ↦
        |((k : ℤ) : ℝ)| ^ (-(2 * m)) :=
      (Real.summable_abs_int_rpow (by linarith)).subtype _
    calc ∑' k : {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) N},
          (ENNReal.ofReal (|((k : ℤ) : ℝ)| ^ (2 * m)))⁻¹
        = ENNReal.ofReal (∑' k : {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) N},
            |((k : ℤ) : ℝ)| ^ (-(2 * m))) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hs]
          exact tsum_congr fun k : {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) N} ↦ by
            rw [← ENNReal.ofReal_inv_of_pos (hpos k), Real.rpow_neg (abs_nonneg _)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal
            ((tsum_abs_int_rpow_neg_le (by linarith) hN).trans_eq ?_)
          ring
  · exact tsum_comp_le_tsum_of_injective Subtype.val_injective
      fun k : ℤ ↦ ENNReal.ofReal (|(k : ℝ)| ^ (2 * m)) * a k ^ 2

end TauCeti
