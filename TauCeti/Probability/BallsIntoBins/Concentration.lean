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
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Data.Nat.Factorial.NatCast
import TauCeti.Probability.BallsIntoBins.Tails
import TauCeti.Probability.BallsIntoBins.UpperThreshold

/-!
# The largest bin load is `log n / log log n`

When each of `n` balls independently chooses one of `n` bins uniformly, the largest load is
`(1 + o(1)) log n / log log n` with probability tending to one as `n → ∞`.

## Main results

* `TauCeti.Probability.tendsto_maxLoad_log_div_log_log_lower`: for every `ε > 0`, the probability
  that no bin receives more than `(1 - ε) log n / log log n` balls tends to zero.
* `TauCeti.Probability.tendsto_maxLoad_log_div_log_log`: for every `ε > 0`, the probability that
  the largest load lies strictly between `(1 - ε) log n / log log n` and
  `(1 + ε) log n / log log n` tends to one.

## References

* M. Raab and A. Steger, *Balls into bins: a simple and tight analysis* (1998), §4,
  equation (6), for the concentration result, proved there by the second moment method.
* M. Mitzenmacher, *The power of two choices in randomized load balancing* (1996),
  Lemma 2.14, for the lower tail through Poissonization, which is the argument used here.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Topology

namespace TauCeti.Probability

/-- The exponent of the lower tail bound tends to `-∞`: at `u = log n`, the prefactor `e √n` is
negligible against `n ^ b / log n`. -/
private theorem tendsto_one_add_half_sub_exp_atBot {b : ℝ} (hb : 0 < b) :
    Tendsto (fun u : ℝ ↦ 1 + u / 2 - exp (-1) * (exp (b * u) / u)) atTop atBot := by
  have hdiv : Tendsto (fun u : ℝ ↦ 1 / 2 - exp (-1) * (exp (b * u) / u ^ (2 : ℝ))) atTop atBot :=
    tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp
      ((tendsto_exp_mul_div_rpow_atTop 2 b hb).const_mul_atTop (exp_pos (-1))))
  refine (tendsto_atBot_add_const_left _ 1 (tendsto_id.atTop_mul_atBot₀ hdiv)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with u hu
  rw [rpow_two, id]
  field_simp
  ring

/-- If `1 < u`, `k ≤ a u / log u + 1` and `k ≤ u`, then `k! ≤ u e^(a u)`. -/
private theorem factorial_le_mul_exp {a u : ℝ} {k : ℕ} (hu : 1 < u)
    (hk : (k : ℝ) ≤ a * (u / log u) + 1) (hku : (k : ℝ) ≤ u) :
    (k.factorial : ℝ) ≤ u * exp (a * u) := by
  have hu0 := zero_lt_one.trans hu
  have hlog := log_pos hu
  calc
    (k.factorial : ℝ) ≤ u ^ k := Nat.cast_factorial_le_pow_of_le hku
    _ = exp (k * log u) := by rw [exp_natCast_mul, exp_log hu0]
    _ ≤ exp ((a * (u / log u) + 1) * log u) := by gcongr
    _ = u * exp (a * u) := by
      rw [show (a * (u / log u) + 1) * log u = log u + a * u by field_simp; ring,
        exp_add, exp_log hu0]

/-- For `n` independent uniform throws into `n` bins and any `ε > 0`, the probability that
every bin receives at most `(1 - ε) log n / log log n` balls tends to zero. -/
theorem tendsto_maxLoad_log_div_log_log_lower {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (uniformOn (Set.univ : Set (Fin n → Fin n))).real
      {ω | (maxLoad (load 1 ω) : ℝ) ≤ (1 - ε) * (log n / log (log n))})
      atTop (𝓝 0) := by
  -- Replacing `1 - ε` by its positive part `a` treats large and small `ε` together.
  let a := max (1 - ε) 0
  have ha : a < 1 := max_lt (by linarith) one_pos
  have ha0 : 0 ≤ a := le_max_right _ _
  have hlog : Tendsto (fun n : ℕ ↦ log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- Eventually `a L + 1 ≤ log n`, because `L / log n = 1 / log log n` tends to zero.
  have hsmall : Tendsto (fun u : ℝ ↦ a / log u + 1 / u) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := a)).div_atTop tendsto_log_atTop).add
      tendsto_inv_atTop_zero
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_exp_atBot.comp ((tendsto_one_add_half_sub_exp_atBot (sub_pos.2 ha)).comp hlog))
  filter_upwards [eventually_ge_atTop 1, hlog.eventually_gt_atTop 1,
    hlog.eventually (hsmall.eventually_le_const one_pos)] with n hn hu hratio
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hu0 := zero_lt_one.trans hu
  have hL : 0 ≤ log n / log (log n) := div_nonneg hu0.le (log_pos hu).le
  -- An integer load at most the threshold is below `k`.
  let k := ⌊a * (log n / log (log n))⌋₊ + 1
  have hk : (k : ℝ) ≤ a * (log n / log (log n)) + 1 := by
    simpa [k] using Nat.floor_le (mul_nonneg ha0 hL)
  have hku : a * (log n / log (log n)) + 1 ≤ log n := by
    have := mul_le_mul_of_nonneg_right hratio hu0.le
    field_simp at this ⊢
    linarith
  have hfac := factorial_le_mul_exp hu hk (hk.trans hku)
  have hsub : {ω : Fin n → Fin n | (maxLoad (load 1 ω) : ℝ) ≤ (1 - ε) * (log n / log (log n))} ⊆
      {ω | maxLoad (load 1 ω) < k} := fun ω hω ↦
    Nat.lt_succ_of_le (Nat.le_floor (hω.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL)))
  calc
    _ ≤ exp 1 * √(n : ℝ) * exp (-(n * exp (-1) / k.factorial)) := by
      simpa [div_self hn0.ne'] using
        (measureReal_mono hsub).trans (uniformOn_real_maxLoad_lt_le hn n k)
    _ ≤ exp 1 * √(n : ℝ) * exp (-(n * exp (-1) / (log n * exp (a * log n)))) := by gcongr
    _ = _ := by
      have hsqrt : √(n : ℝ) = exp (log n / 2) := by rw [exp_half, exp_log hn0]
      rw [hsqrt, ← exp_add, ← exp_add, Function.comp_apply, Function.comp_apply]
      congr 1
      rw [sub_mul, one_mul, exp_sub, exp_log hn0]
      field_simp
      ring

/-- **The largest load of `n` balls in `n` bins.** For `n` independent uniform throws into `n`
bins and any `ε > 0`, the probability that the largest load lies strictly between
`(1 - ε) log n / log log n` and `(1 + ε) log n / log log n` tends to one. -/
theorem tendsto_maxLoad_log_div_log_log {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (uniformOn (Set.univ : Set (Fin n → Fin n))).real
      {ω | (1 - ε) * (log n / log (log n)) < maxLoad (load 1 ω) ∧
        (maxLoad (load 1 ω) : ℝ) < (1 + ε) * (log n / log (log n))})
      atTop (𝓝 1) := by
  have hlim := ((tendsto_maxLoad_log_div_log_log_lower hε).add
    (tendsto_maxLoad_log_div_log_log_upper hε)).const_sub 1
  rw [add_zero, sub_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_
    (.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : NeZero n := ⟨by omega⟩
  rw [sub_le_comm, ← probReal_compl_eq_one_sub .of_discrete]
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
  simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_lt, Set.mem_union] using hω

end TauCeti.Probability
