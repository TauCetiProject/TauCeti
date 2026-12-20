/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.AnalyticGenFun
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Complex.Log.LambertSeries
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# The minor-arc bound for the partition generating function

Away from the positive real axis the partition generating function `P(q) = ∑ p(n) qⁿ`
(`TauCeti.partitionGenFun`) is much smaller than on it. Comparing the Lambert series of `log P` at
`q` and at `‖q‖` term by term, and keeping the first term, gives
`‖P(q)‖ ≤ ‖P(‖q‖)‖ exp (Re (q / (1 - q)) - ‖q‖ / (1 - ‖q‖))`. At `q = e^{-(t + iθ)}` with
`t ≤ |θ| ≤ π` the exponent is at most `1 - 1 / (11t)`, so `P` is exponentially smaller there than
at `e^{-t}` as `t → 0`. This is the estimate on the minor arcs in the circle method for `p(n)`.

## Main results

* `TauCeti.norm_partitionGenFun_le_mul_exp`: the comparison of `‖P(q)‖` with `‖P(‖q‖)‖`.
* `TauCeti.norm_partitionGenFun_exp_neg_le_of_le_abs`: the explicit bound for `t ≤ |θ| ≤ π`.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Section VIII.6, pp. 574–579.
* B. Braams, `lean-COMB`, file `COMB/Asymptotics/HardyRamanujan/MinorArc.lean`,
  <https://github.com/bjbraams/lean-COMB>, whose lower bound for `‖1 - e^{-(t + iθ)}‖` is followed
  here.
-/

public section

open Complex
open scoped Real

namespace TauCeti

/-- **Comparison of the partition generating function with its values on the real axis**:
`‖P(q)‖ ≤ ‖P(‖q‖)‖ exp (Re (q / (1 - q)) - ‖q‖ / (1 - ‖q‖))`. Outside the open unit disc both sides
are `0`. -/
theorem norm_partitionGenFun_le_mul_exp (q : ℂ) :
    ‖partitionGenFun q‖ ≤
      ‖partitionGenFun (‖q‖ : ℂ)‖ * Real.exp ((q / (1 - q)).re - ‖q‖ / (1 - ‖q‖)) := by
  rcases le_or_gt 1 ‖q‖ with hq | hq
  · rw [partitionGenFun_eq_zero_of_one_le_norm hq, norm_zero]
    positivity
  have hq' : ‖(‖q‖ : ℂ)‖ < 1 := by rwa [norm_real, norm_norm]
  -- The logarithms of both sides are the sums of real series, which are compared term by term.
  have hlog {w : ℂ} (hw : ‖w‖ < 1) :=
    hasSum_re (summable_norm_pow_div_mul_one_sub_pow hw).of_norm.hasSum
  have hterm (k : ℕ) : ((‖q‖ : ℂ) ^ (k + 1) / ((k + 1) * (1 - (‖q‖ : ℂ) ^ (k + 1)))).re =
      ‖q‖ ^ (k + 1) / ((k + 1) * (1 - ‖q‖ ^ (k + 1))) := by
    exact_mod_cast ofReal_re (‖q‖ ^ (k + 1) / ((k + 1) * (1 - ‖q‖ ^ (k + 1))))
  have hle := le_hasSum ((hlog hq').sub (hlog hq)) 0 fun k _ ↦ by
    rw [hterm, sub_nonneg]
    exact (re_le_norm _).trans (norm_pow_div_mul_one_sub_pow_le hq k)
  rw [hterm] at hle
  simp only [zero_add, pow_one, Nat.cast_zero, one_mul] at hle
  rw [partitionGenFun_eq_exp_tsum hq, partitionGenFun_eq_exp_tsum hq', norm_exp, norm_exp,
    ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-- For `t ≤ 1 / 11` and `t ≤ |θ| ≤ π`, the point `e^{-(t + iθ)}` has distance at least
`11 t / 10` from `1`. -/
private theorem le_norm_one_sub_exp {t θ : ℝ} (ht : t ≤ 1 / 11) (hθ1 : t ≤ |θ|) (hθ2 : |θ| ≤ π) :
    11 / 10 * t ≤ ‖1 - cexp (-(t + θ * I))‖ := by
  rcases le_or_gt t 0 with ht0 | ht0
  · exact (by linarith : 11 / 10 * t ≤ 0).trans (norm_nonneg _)
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  set r := Real.exp (-t)
  have hr : 1 - t ≤ r := Real.one_sub_le_exp_neg t
  have hr' : r ≤ 1 + -t + (-t) ^ 2 / 2 := Real.exp_le_one_add_add_sq_div_two_of_nonpos (by linarith)
  have hre : (cexp (-(t + θ * I))).re = r * Real.cos θ := by simp [exp_re, r]
  have hnorm : ‖1 - cexp (-(t + θ * I))‖ ^ 2 = (1 - r) ^ 2 + 2 * r * (1 - Real.cos θ) := by
    have hn : ‖cexp (-(t + θ * I))‖ = r := by simp [norm_exp, r]
    rw [← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq (cexp _), hn, one_mul, conj_re, hre,
      normSq_one]
    ring
  have hπ : π ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hcos : t ^ 2 / 5 ≤ 1 - Real.cos θ := by
    have hθ : t ^ 2 ≤ θ ^ 2 := sq_abs θ ▸ pow_le_pow_left₀ ht0.le hθ1 2
    calc t ^ 2 / 5 = 2 / 10 * t ^ 2 := by ring
      _ ≤ 2 / π ^ 2 * θ ^ 2 := by gcongr
      _ ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one_sub_mul_cos_sq hθ2]
  have h1 : (21 / 22 * t) ^ 2 ≤ (1 - r) ^ 2 := pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  have h2 : 2 * (10 / 11) * (t ^ 2 / 5) ≤ 2 * r * (1 - Real.cos θ) := by
    gcongr
    linarith
  rw [hnorm]
  linarith [sq_nonneg t]

/-- **Explicit minor-arc bound**: `‖P(e^{-(t + iθ)})‖ ≤ ‖P(e^{-t})‖ exp (1 - 1 / (11t))` for
`t ≤ |θ| ≤ π`. For `t ≤ 0` both sides are `0`. -/
theorem norm_partitionGenFun_exp_neg_le_of_le_abs {t θ : ℝ} (hθ1 : t ≤ |θ|) (hθ2 : |θ| ≤ π) :
    ‖partitionGenFun (cexp (-(t + θ * I)))‖ ≤
      ‖partitionGenFun (Real.exp (-t))‖ * Real.exp (1 - 1 / (11 * t)) := by
  set q := cexp (-(t + θ * I))
  have hq : ‖q‖ = Real.exp (-t) := by simp [norm_exp, q]
  -- If the exponent on the right is nonnegative, then `‖P(q)‖ ≤ ‖P(‖q‖)‖` is enough.
  rcases le_or_gt (1 / (11 * t)) 1 with h | h
  · refine (norm_partitionGenFun_le q).trans ?_
    rw [hq]
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (sub_nonneg.2 h))
  have ht0 : 0 < t := by
    by_contra! ht
    exact absurd h (not_lt.2 ((one_div_nonpos.2 (by linarith)).trans zero_le_one))
  have ht : t ≤ 1 / 11 := by
    rw [lt_div_iff₀ (by positivity)] at h
    linarith
  refine (norm_partitionGenFun_le_mul_exp q).trans ?_
  rw [hq]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  have hr : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht0)
  have hne : 1 - q ≠ 0 := fun h ↦ by
    rw [← sub_eq_zero.1 h, norm_one] at hq
    exact hr.ne hq.symm
  -- Both fractions are `1 / (1 - w) - 1`, with `|1 - q| ≥ 11 t / 10` and `1 - e^{-t} ≤ t`.
  have hA : (q / (1 - q)).re ≤ 1 / (11 / 10 * t) - 1 := by
    have : q / (1 - q) = (1 - q)⁻¹ - 1 := by field_simp; ring
    rw [this, sub_re, one_re]
    gcongr
    refine (re_le_norm _).trans ?_
    rw [norm_inv, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (le_norm_one_sub_exp ht hθ1 hθ2)
  have hB : 1 / t - 1 ≤ Real.exp (-t) / (1 - Real.exp (-t)) := by
    have := sub_pos.2 hr
    rw [show Real.exp (-t) / (1 - Real.exp (-t)) = 1 / (1 - Real.exp (-t)) - 1 by field_simp; ring]
    gcongr
    linarith [Real.one_sub_le_exp_neg t]
  have : 1 / (11 / 10 * t) - 1 / t = -(1 / (11 * t)) := by field_simp; norm_num
  linarith

end TauCeti
