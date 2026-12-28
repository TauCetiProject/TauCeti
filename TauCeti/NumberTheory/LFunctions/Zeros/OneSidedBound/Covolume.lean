/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Covolume comparison for a one-sided prime-sum bound

An upper covolume bound on a nearly full-dimensional span and a lower bound involving
its index share a main term. Cancelling the main term controls the weighted remainder
that occurs only in the upper bound. We retain the exact contribution of the rank deficit,
then deduce a fourth-power bound under the hypotheses of `New.star_inequality` in
`lsernau/grh-lean` (commit `72fead1`). A second comparison keeps both covolume
errors on the cubic scale when the cost of a translate is only logarithmic.
-/

public section

open Real

namespace TauCeti.OneSidedBound

/-- Cancelling the main term preserves a correction for the part of the target that the
family does not span. Here `U` and `L` are the upper and lower covolume errors per dimension,
`i` is the log-index bound, and `r` is the weighted remainder. No sign assumptions are needed. -/
theorem weightedRemainder_add_defect_le {n d H r U L c i : ℝ}
    (hc : c ≤ n * (H - r + U)) (hlower : d * (H - L) ≤ c + 2 * i) :
    n * r + (d - n) * (H + U) ≤ d * (U + L) + 2 * i := by
  linear_combination hc + hlower

/-- Compare upper and lower covolume estimates at any scale. If the span has relative
dimension at least `τ`, it suffices to cover the sum of the two errors and twice the
index per target dimension by `τ * R`. The weighted remainder need not be nonnegative. -/
theorem weightedRemainder_le_of_covolume_comparison {n d τ H r U L I c i R : ℝ}
    (hn : 0 < n) (hnd : n ≤ d) (hspan : τ * d ≤ n) (hH : 0 ≤ H + U) (hR : 0 ≤ R)
    (hc : c ≤ n * (H - r + U)) (hi : i ≤ d * I) (hlower : d * (H - L) ≤ c + 2 * i)
    (hbudget : U + L + 2 * I ≤ τ * R) :
    r ≤ R := by
  apply le_of_mul_le_mul_left _ hn
  have hdef := mul_nonneg (sub_nonneg.mpr hnd) hH
  have htotal := mul_le_mul_of_nonneg_left hbudget (hn.le.trans hnd)
  have hrank := mul_le_mul_of_nonneg_right hspan hR
  linear_combination weightedRemainder_add_defect_le hc hlower + hdef + 2 * hi + htotal + hrank

private theorem covolume_scale_bounds {n d : ℕ} {b : ℝ}
    (hb : 64 ≤ log b) (hd : 0 < d) (hspan : (1 - 4 / b ^ 2) * (d : ℝ) ≤ n) :
    0 < (n : ℝ) ∧ (999 / 1000 : ℝ) * d ≤ n ∧ log (1 + 2 * b ^ 2) ≤ 2 + 2 * log b := by
  have hb₀ : b ≠ 0 := by rintro rfl; norm_num at hb
  have hb₂ : 65 ^ 2 ≤ b ^ 2 := by
    rw [← sq_abs b]
    have h := log_le_sub_one_of_pos (abs_pos.mpr hb₀)
    rw [log_abs] at h
    gcongr
    linarith
  have hfrac : (999 / 1000 : ℝ) ≤ 1 - 4 / b ^ 2 := by
    have h : 4 / b ^ 2 ≤ (1 / 1000 : ℝ) :=
      (div_le_iff₀ (sq_pos_of_ne_zero hb₀)).mpr (by linarith)
    linarith
  have hdim := (mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg d)).trans hspan
  refine ⟨lt_of_lt_of_le (by positivity) hdim, hdim, ?_⟩
  calc
    log (1 + 2 * b ^ 2) ≤ log (3 * b ^ 2) := by gcongr; linarith
    _ = log 3 + 2 * log b := by
      rw [log_mul (by norm_num) (pow_ne_zero _ hb₀), log_pow]
      norm_num
    _ ≤ _ := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]

/-- The original upper, lower and index bounds give a fourth power of `log b` uniformly
for `log b ≥ 64`. The two covolume errors cost four units and the index costs at most
`40 + 40 / log b` units before division by the relative dimension of the span. -/
theorem weightedRemainder_le_log_pow_four {n d : ℕ} {b A H r c i : ℝ}
    (hb : 64 ≤ log b) (hd : 0 < d) (hnd : n ≤ d)
    (hspan : (1 - 4 / b ^ 2) * (d : ℝ) ≤ n) (hA : 0 ≤ A) (hH : 0 ≤ H + A * log b ^ 4)
    (hc : c ≤ (n : ℝ) * (H - r + A * log b ^ 4))
    (hi : i ≤ (d : ℝ) * (10 * log (1 + 2 * b ^ 2) * (A * log b ^ 3)))
    (hlower : (d : ℝ) * (H - 3 * A * log b ^ 4) ≤ c + 2 * i) :
    r ≤ 45 * (A * log b ^ 4) := by
  obtain ⟨hn, hdim, hlog⟩ := covolume_scale_bounds hb hd hspan
  have : 0 ≤ log b := by linarith
  refine weightedRemainder_le_of_covolume_comparison hn (by exact_mod_cast hnd) hdim hH
    (by positivity) hc hi hlower ?_
  have h : 4 * log b + 20 * log (1 + 2 * b ^ 2) ≤ 999 / 1000 * (45 * log b) := by
    linarith
  linear_combination A * log b ^ 3 * h

/-- A cubic remainder estimate for a size cost of three units, a lower covolume
cost of five units and an index cost of `512 * A * log b` per translate and source
dimension. Count source dimensions with multiplicity across translates, so the budget
is `#t * dim U ≤ 5 * log (1 + 2 * b²) * d` for translates `t` of a source `U`.

The costs 3, 5 and 512 are motivated by the estimates in
leanprover-community/riemann-hypothesis#21075 and
leanprover-community/riemann-hypothesis#21073. -/
theorem weightedRemainder_le_log_cube {n d : ℕ} {b A H r c i : ℝ}
    (hb : 16384 ≤ log b) (hd : 0 < d) (hnd : n ≤ d)
    (hspan : (1 - 4 / b ^ 2) * (d : ℝ) ≤ n) (hA : 0 ≤ A) (hH : 0 ≤ H + 3 * (A * log b ^ 3))
    (hc : c ≤ (n : ℝ) * (H - r + 3 * (A * log b ^ 3)))
    (hi : i ≤ (d : ℝ) * (2560 * log (1 + 2 * b ^ 2) * (A * log b)))
    (hlower : (d : ℝ) * (H - 5 * (A * log b ^ 3)) ≤ c + 2 * i) :
    r ≤ 9 * (A * log b ^ 3) := by
  obtain ⟨hn, hdim, hlog⟩ := covolume_scale_bounds (by linarith : 64 ≤ log b) hd hspan
  have hL : 0 ≤ log b := by linarith
  refine weightedRemainder_le_of_covolume_comparison hn (by exact_mod_cast hnd) hdim hH
    (by positivity) hc hi hlower ?_
  have h : 8 * log b ^ 2 + 5120 * log (1 + 2 * b ^ 2) ≤ 999 / 1000 * (9 * log b ^ 2) := by
    linarith [mul_le_mul_of_nonneg_right hb hL]
  linear_combination A * log b * h

/-- Compare the covolume and index bounds for a family of rank `n` in a target of rank `d`.
Here `A` is the product of the number of infinite places and the large derivative order,
`H` is the shared main amount, and `r` is the total remainder weighted by the chain length.
A span missing at most a fraction `4/b²` of the target suffices for `r ≤ A (log b)^5`. -/
theorem weightedRemainder_le_of_covolume_bounds {n d : ℕ} {b A H r c i : ℝ}
    (hb : 64 ≤ log b) (hd : 0 < d) (hnd : n ≤ d)
    (hspan : (1 - 4 / b ^ 2) * (d : ℝ) ≤ n) (hA : 0 ≤ A) (hH : 0 ≤ H + A * log b ^ 4)
    (hc : c ≤ (n : ℝ) * (H - r + A * log b ^ 4))
    (hi : i ≤ (d : ℝ) * (10 * log (1 + 2 * b ^ 2) * (A * log b ^ 3)))
    (hlower : (d : ℝ) * (H - 3 * A * log b ^ 4) ≤ c + 2 * i) :
    r ≤ A * log b ^ 5 := by
  refine (weightedRemainder_le_log_pow_four hb hd hnd hspan hA hH hc hi hlower).trans ?_
  have h : 45 ≤ log b := by linarith
  linear_combination A * log b ^ 4 * h

end TauCeti.OneSidedBound
