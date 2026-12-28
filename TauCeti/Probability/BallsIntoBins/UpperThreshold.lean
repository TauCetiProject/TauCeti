/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.UniformOn
public import TauCeti.Combinatorics.Optimization.ListSchedule
public import TauCeti.Probability.BallsIntoBins.Basic
import TauCeti.Probability.BallsIntoBins.Tails

/-!
# The upper threshold for the largest bin load

When each of `n` balls independently chooses one of `n` bins uniformly,
`TauCeti.Probability.tendsto_maxLoad_log_div_log_log_upper` gives the upper half of the
classical concentration result for the largest load. For every `ε > 0`, the probability
of reaching or exceeding `(1 + ε) log n / log log n` tends to zero as `n → ∞`.

## References

* M. Raab and A. Steger, *Balls into bins: a simple and tight analysis* (1998), §4,
  equation (6), for the concentration result.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Topology

namespace TauCeti.Probability

/-- For `n` independent uniform throws into `n` bins and any `ε > 0`, the probability that
some bin receives at least `(1 + ε) log n / log log n` balls tends to zero. -/
theorem tendsto_maxLoad_log_div_log_log_upper {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (uniformOn (Set.univ : Set (Fin n → Fin n))).real
      {ω | (1 + ε) * (log n / log (log n)) ≤ (maxLoad (load 1 ω) : ℝ)})
      atTop (𝓝 0) := by
  let c := ε / 2
  have hc : 0 < c := half_pos hε
  have hlog : Tendsto (fun n : ℕ ↦ log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- For k the ceiling of the threshold, use n / k! ≤ n exp(x) / x^k at x = c log n.
  -- Once x ≥ 1, rounding up only decreases the bound. Its log divided by log n
  -- is then at most 1 + c - (1 + ε) (1 + log c / log log n), which tends to -ε / 2.
  have herr : Tendsto (fun n : ℕ ↦ log c / log (log n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp hlog)
  have hcoeff := ((herr.const_add 1).const_mul (1 + ε)).const_sub (1 + c)
  have hneg : 1 + c - (1 + ε) * (1 + 0) < 0 := by
    simpa [c, sub_neg] using half_lt_self hε
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_exp_atBot.comp (hlog.atTop_mul_neg hneg hcoeff))
  filter_upwards [eventually_ge_atTop 1, hlog.eventually_gt_atTop 1,
    (hlog.const_mul_atTop hc).eventually_ge_atTop 1] with n hn hln hx
  let t := (1 + ε) * (log n / log (log n))
  let k := ⌈t⌉₊
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  calc
    _ ≤ (n : ℝ) / k.factorial := by
      simpa only [k, t, Nat.ceil_le, div_self hn', one_pow, mul_one] using
        uniformOn_real_le_maxLoad_le hn n k
    _ ≤ _ := by
      rw [Function.comp_apply]
      apply le_exp_of_log_le
      rw [log_div hn' (by positivity)]
      have hx' := zero_lt_one.trans_le hx
      have hfac := (log_le_iff_le_exp (by positivity)).2 (pow_div_factorial_le_exp _ hx'.le k)
      rw [log_div (by positivity) (by positivity), log_pow] at hfac
      have hk := mul_le_mul_of_nonneg_right (Nat.le_ceil t) (log_nonneg hx)
      calc
        _ ≤ log n + c * log n - t * log (c * log n) := by linear_combination hfac + hk
        _ = _ := by
          rw [log_mul hc.ne' (zero_lt_one.trans hln).ne']
          dsimp only [t]
          field_simp [(log_pos hln).ne']
          ring

end TauCeti.Probability
