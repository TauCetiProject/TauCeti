/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Explicit bounds for tails of `p`-series

For `p > 1` and a natural number `N ≥ 1`, comparison with the integral of `x ^ (-p)` over
`(N, ∞)` gives `∑_{n > N} n ^ (-p) ≤ N ^ (1 - p) / (p - 1)`, with an explicit constant. Summing
over both signs gives `∑_{|k| > N} |k| ^ (-p) ≤ 2 N ^ (1 - p) / (p - 1)` over the integers.
For `p = 2`, telescoping gives the sharper `∑_{n > T} 1 / n² ≤ 1 / (T + 1/2)`, also at `T = 0`.

## Main results

* `TauCeti.tsum_natCast_add_rpow_neg_le`: `∑' n : ℕ, (n + N + 1) ^ (-p) ≤ N ^ (1 - p) / (p - 1)`.
* `TauCeti.tsum_compl_Icc_abs_int_rpow_neg_le`: the sum of `|k| ^ (-p)` over the integers
  `k` outside
  `[-N, N]` is at most `2 * N ^ (1 - p) / (p - 1)`.
* `TauCeti.sum_range_natCast_add_one_rpow_neg_le`: for `p > 1`, every partial sum of the
  `p`-series is at most `p / (p - 1)`, the first term plus the bound on the tail beyond it.
* `TauCeti.tsum_one_div_natCast_add_sq_le`: `∑_{n > T} 1 / n² ≤ 1 / (T + 1/2)` for every `T ≥ 0`, by
  telescoping rather than by the integral.
* `TauCeti.abs_tsum_nat_add_le_of_abs_le_one_div_sq`: the same bound for the tail beyond `T`
  of any real series whose terms satisfy `|f n| ≤ 1 / n²` for `n > T`.

The two integral-comparison bounds, `tsum_natCast_add_rpow_neg_le` and
`tsum_compl_Icc_abs_int_rpow_neg_le`, are stated for `1 ≤ p`; at `p = 1` the series diverges and
both sides are `0`, by the conventions for a sum that does not converge and for division by `0`. The
finite partial-sum bound is not covered by this endpoint convention: it requires `1 < p`.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- **The tail of a `p`-series is bounded by an integral.** For `1 < p` and `N ≥ 1`,
`∑_{n > N} n ^ (-p) ≤ N ^ (1 - p) / (p - 1)`, the integral of `x ^ (-p)` over `(N, ∞)`.
At `p = 1` this is instead an identity between the zero values assigned by Lean to the
divergent real `tsum` and to division by zero; it does not bound the divergent harmonic series. -/
theorem tsum_natCast_add_rpow_neg_le {p : ℝ} (hp : 1 ≤ p) {N : ℕ} (hN : 0 < N) :
    ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-p) ≤ (N : ℝ) ^ (1 - p) / (p - 1) := by
  rcases hp.eq_or_lt with rfl | hp
  · -- The harmonic series diverges, so both sides are `0`.
    rw [tsum_eq_zero_of_not_summable fun h ↦ Real.not_summable_natCast_inv
      ((summable_nat_add_iff (N + 1)).1
        (by simpa only [Real.rpow_neg_one, add_assoc] using h))]
    simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h := AntitoneOn.tsum_comp_add_le_integral (f := fun x : ℝ ↦ x ^ (-p)) N
    ((Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith)).mono
      (fun _ hx ↦ hN'.trans_le hx))
    (integrableOn_Ioi_rpow_of_lt (by linarith) hN')
    (fun t ht ↦ Real.rpow_nonneg (hN'.le.trans ht.le) _)
  rw [integral_Ioi_rpow_of_lt (by linarith) hN'] at h
  refine h.trans_eq ?_
  have hexp : 1 - p = -p + 1 := by ring
  have hden : p - 1 = -(-p + 1) := by ring
  rw [hexp, hden, div_neg, neg_div]

/-- **The two-sided tail of a `p`-series over the integers.** For `1 < p` and `N ≥ 1`,
`∑_{|k| > N} |k| ^ (-p) ≤ 2 * N ^ (1 - p) / (p - 1)`. The sum counts both signs of `k`, hence
the factor `2`. At `p = 1`, Lean assigns zero to both the divergent real `tsum` and
the right side; this endpoint does not bound the divergent harmonic series. -/
theorem tsum_compl_Icc_abs_int_rpow_neg_le {p : ℝ} (hp : 1 ≤ p) {N : ℕ} (hN : 0 < N) :
    ∑' k : {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) N}, |(k : ℝ)| ^ (-p) ≤
      2 * (N : ℝ) ^ (1 - p) / (p - 1) := by
  rcases hp.eq_or_lt with rfl | hp
  · -- The harmonic series diverges, so both sides are `0`.
    rw [tsum_eq_zero_of_not_summable fun h ↦ Real.not_summable_natCast_inv ?_]
    · simp
    · have hZ : Summable fun k : ℤ ↦ |(k : ℝ)| ^ (-1 : ℝ) :=
        (Finset.summable_compl_iff (f := fun k : ℤ ↦ |(k : ℝ)| ^ (-1 : ℝ)) _).1 h
      exact (hZ.comp_injective Nat.cast_injective).congr fun n ↦ by
        rw [Function.comp_apply, Int.cast_natCast, abs_of_nonneg n.cast_nonneg, Real.rpow_neg_one]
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
  have hnat : (fun n : ℕ ↦ F n) = (Set.Ioi N).indicator
      (fun n : ℕ ↦ (n : ℝ) ^ (-p)) := by
    funext n
    have hmem : (n : ℤ) ∉ Finset.Icc (-(N : ℤ)) N ↔ N < n := by
      simp only [Finset.mem_Icc]
      omega
    simp only [F, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ioi, hmem,
      Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hpnat : ∑' n : ℕ+, F n = ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-p) := by
    have hnatSum : ∑' n : ℕ+, F n = ∑' n : ℕ, F n := by
      simpa only [Function.comp_apply, Nat.cast_zero, h0, zero_add] using
        tsum_zero_pnat_eq_tsum_nat (hF.comp_injective Nat.cast_injective)
    rw [hnatSum, hnat, ← tsum_subtype]
    simpa only [add_assoc] using
      tsum_Ioi_eq_tsum_nat_add (fun n : ℕ ↦ (n : ℝ) ^ (-p)) N
  -- The subtype `{k // k ∉ s}` is the coercion of the set `{k | k ∉ s}` to a type.
  have hsub : ∑' k : {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) N}, |(k : ℝ)| ^ (-p) = ∑' k, F k :=
    tsum_subtype {k : ℤ | k ∉ Finset.Icc (-(N : ℤ)) N} fun k ↦ |(k : ℝ)| ^ (-p)
  rw [hsub, tsum_int_eq_zero_add_two_mul_tsum_pnat heven hF, h0, zero_add, hpnat,
    two_nsmul, ← two_mul]
  simpa only [mul_div_assoc] using
    mul_le_mul_of_nonneg_left (tsum_natCast_add_rpow_neg_le hp.le hN) (by norm_num : (0 : ℝ) ≤ 2)

/-- **Partial sums of a `p`-series.** For `1 < p`, every partial sum
`∑_{k=1}^n k ^ (-p)` is at most `p / (p - 1) = 1 + 1 / (p - 1)`: the first term is one and the
rest is bounded by the integral of `x ^ (-p)` over `(1, ∞)`. -/
theorem sum_range_natCast_add_one_rpow_neg_le {p : ℝ} (hp : 1 < p) (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ (-p) ≤ p / (p - 1) := by
  have hsum : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-p) :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith))
  have htail := tsum_natCast_add_rpow_neg_le hp.le one_pos
  rw [Nat.cast_one, Real.one_rpow] at htail
  calc
    _ ≤ ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-p) :=
      hsum.sum_le_tsum _ fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    _ = 1 + ∑' k : ℕ, ((k + 1 + 1 : ℕ) : ℝ) ^ (-p) := by
      rw [hsum.tsum_eq_zero_add]
      simp
    _ ≤ 1 + 1 / (p - 1) := by gcongr
    _ = p / (p - 1) := by field_simp [(sub_pos.2 hp).ne']; ring

/-- **The tail of `∑ 1 / n²` by telescoping.** For every natural number `T`,
`∑_{n > T} 1 / n² ≤ 1 / (T + 1/2)`: each term is at most
`1 / (n - 1/2) - 1 / (n + 1/2) = 1 / (n² - 1/4)`, and these telescope. -/
theorem tsum_one_div_natCast_add_sq_le (T : ℕ) :
    ∑' k : ℕ, 1 / ((k + (T + 1) : ℕ) : ℝ) ^ 2 ≤ 1 / ((T : ℝ) + 1 / 2) := by
  refine Real.tsum_le_of_sum_range_le (fun k ↦ by positivity) fun K ↦ ?_
  set a : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + T + 1 / 2) with ha
  have hterm (k : ℕ) : 1 / ((k + (T + 1) : ℕ) : ℝ) ^ 2 ≤ a k - a (k + 1) := by
    simp only [ha]
    push_cast
    rw [div_sub_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc ∑ k ∈ Finset.range K, 1 / ((k + (T + 1) : ℕ) : ℝ) ^ 2
      ≤ ∑ k ∈ Finset.range K, (a k - a (k + 1)) := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = a 0 - a K := Finset.sum_range_sub' a K
    _ ≤ 1 / ((T : ℝ) + 1 / 2) := by
        have : 0 ≤ a K := by positivity
        simp only [ha, Nat.cast_zero, zero_add] at this ⊢
        linarith

/-- **The tail of a series dominated by `1 / n²`.** If `|f n| ≤ 1 / n²` for every `n > T`, then
`|∑_{n > T} f n| ≤ 1 / (T + 1/2)`, by comparison with `tsum_one_div_natCast_add_sq_le`. -/
theorem abs_tsum_nat_add_le_of_abs_le_one_div_sq {f : ℕ → ℝ} {T : ℕ}
    (hf : ∀ n, T < n → |f n| ≤ 1 / (n : ℝ) ^ 2) :
    |∑' k : ℕ, f (k + (T + 1))| ≤ 1 / ((T : ℝ) + 1 / 2) := by
  have hs : Summable fun k : ℕ ↦ 1 / ((k + (T + 1) : ℕ) : ℝ) ^ 2 :=
    (summable_nat_add_iff (T + 1)).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  rw [← Real.norm_eq_abs]
  exact (tsum_of_norm_bounded hs.hasSum fun k ↦ hf _ (by omega)).trans
    (tsum_one_div_natCast_add_sq_le T)

end TauCeti
