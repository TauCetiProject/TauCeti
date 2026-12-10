/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Binomial.Basic
public import TauCeti.Probability.Moments.PoissonChernoff
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Chernoff bounds for the binomial law

The moment generating function `(1 - p + p e^s)^N` of `B ~ Bin(N, p)` is at most
`exp (N p (e^s - 1))`, that of the Poisson law of the same mean. The Chernoff bounds of
`TauCeti.Probability.Moments.PoissonChernoff` therefore apply: for real `t`,

* `P(B ≥ t) ≤ (m / t)^t e^(t - m)` whenever `N p ≤ m ≤ t`;
* `P(B ≤ t) ≤ (m / t)^t e^(t - m)` whenever `0 ≤ t ≤ m ≤ N p`.

With `m = N p` these are the two bounds of Mitzenmacher–Richa–Sitaraman, Lemma 3; allowing an
upper or a lower estimate `m` of the mean is what applications to sums dominated by a binomial
law need. Two specializations are recorded: `P(B ≥ e m) ≤ e^(-m)` for `m ≥ N p`, and
`P(B ≤ m / 2) ≤ e^(-m / 8)` for `0 ≤ m ≤ N p`.

An upper tail beginning at least six times the mean has mass at most `2⁻ᵏ`,
where `k` is the first index in the tail. This is useful when taking a union
bound over many windows of Bernoulli trials.

## Main results

* `TauCeti.Probability.mgf_id_map_cast_binomial_le`: the Poisson domination of the moment
  generating function;
* `TauCeti.Probability.binomial_real_ge_le_rpow_mul_exp`,
  `TauCeti.Probability.binomial_real_le_le_rpow_mul_exp`: the upper and lower Chernoff bounds;
* `TauCeti.Probability.binomial_real_ge_exp_one_mul_le_exp_neg`,
  `TauCeti.Probability.binomial_real_le_half_le_exp_neg`: their two standard specializations;
* `TauCeti.Probability.binomial_real_Ici_le_half_pow`: the bound `2⁻ᵏ` far in the upper tail.

## References

* M. Mitzenmacher, A. W. Richa, R. Sitaraman, *The power of two random choices: a survey of
  techniques and results*, in Handbook of Randomized Computing, Kluwer, 2001, Lemma 3.
-/

public section

open MeasureTheory ProbabilityTheory Set Real

namespace TauCeti.Probability

/-- The moment generating function of the real binomial law `Bin(N, p)` is at most that of the
Poisson law of mean `N p`. -/
theorem mgf_id_map_cast_binomial_le (N : ℕ) (p : unitInterval) (s : ℝ) :
    mgf id Bin(ℝ, N, p) s ≤ exp (N * p * (exp s - 1)) := by
  rw [mgf_id_map_cast_binomial, mul_assoc, exp_natCast_mul]
  have hbase : 1 - (p : ℝ) + p * exp s = p * (exp s - 1) + 1 := by ring
  rw [hbase]
  gcongr
  · nlinarith [p.property.2, mul_nonneg p.property.1 (exp_pos s).le]
  · exact add_one_le_exp _

/-- **Chernoff bound for the binomial upper tail.** If `N p ≤ m ≤ t`, then
`P(Bin(N, p) ≥ t) ≤ (m / t)^t e^(t - m)` (real power). -/
theorem binomial_real_ge_le_rpow_mul_exp {N : ℕ} {p : unitInterval} {m t : ℝ}
    (hm : N * (p : ℝ) ≤ m) (hmt : m ≤ t) :
    (binomial N p).real {j | t ≤ (j : ℝ)} ≤ (m / t) ^ t * exp (t - m) := by
  -- Transport the event to the real binomial law `Bin(ℝ, N, p)`.
  refine (map_measureReal_apply measurable_from_nat (s := {x : ℝ | t ≤ id x})
    measurableSet_Ici).symm.trans_le (measureReal_ge_le_rpow_mul_exp_of_mgf_le
      ((mul_nonneg N.cast_nonneg p.property.1).trans hm) hmt
      (fun s _ ↦ integrable_map_cast_binomial _) fun s hs ↦ ?_)
  refine (mgf_id_map_cast_binomial_le N p s).trans (exp_le_exp.2 ?_)
  gcongr
  linarith [one_le_exp hs]

/-- **Chernoff bound for the binomial lower tail.** If `0 ≤ t ≤ m ≤ N p`, then
`P(Bin(N, p) ≤ t) ≤ (m / t)^t e^(t - m)` (real power); for `t = 0` the bound is `e^(-m)`. -/
theorem binomial_real_le_le_rpow_mul_exp {N : ℕ} {p : unitInterval} {m t : ℝ}
    (ht : 0 ≤ t) (htm : t ≤ m) (hm : m ≤ N * (p : ℝ)) :
    (binomial N p).real {j | (j : ℝ) ≤ t} ≤ (m / t) ^ t * exp (t - m) := by
  -- Transport the event to the real binomial law `Bin(ℝ, N, p)`.
  refine (map_measureReal_apply measurable_from_nat (s := {x : ℝ | id x ≤ t})
    measurableSet_Iic).symm.trans_le (measureReal_le_le_rpow_mul_exp_of_mgf_le ht htm
      (fun s _ ↦ integrable_map_cast_binomial _) fun s hs ↦ ?_)
  refine (mgf_id_map_cast_binomial_le N p s).trans (exp_le_exp.2 ?_)
  exact mul_le_mul_of_nonpos_right hm (by linarith [exp_le_one_iff.2 hs])

/-- If `N p ≤ m`, then `P(Bin(N, p) ≥ e m) ≤ e^(-m)`. -/
theorem binomial_real_ge_exp_one_mul_le_exp_neg {N : ℕ} {p : unitInterval} {m : ℝ}
    (hm : N * (p : ℝ) ≤ m) :
    (binomial N p).real {j | exp 1 * m ≤ (j : ℝ)} ≤ exp (-m) := by
  have hm0 : 0 ≤ m := (mul_nonneg N.cast_nonneg p.property.1).trans hm
  refine (binomial_real_ge_le_rpow_mul_exp hm
    (le_mul_of_one_le_left hm0 (one_le_exp zero_le_one))).trans_eq ?_
  rcases hm0.eq_or_lt with rfl | hm0
  · simp
  rw [div_mul_cancel_right₀ hm0.ne', ← exp_neg, ← exp_mul, ← exp_add]
  congr 1
  ring

/-- If `0 ≤ m ≤ N p`, then `P(Bin(N, p) ≤ m / 2) ≤ e^(-m / 8)`. -/
theorem binomial_real_le_half_le_exp_neg {N : ℕ} {p : unitInterval} {m : ℝ}
    (hm0 : 0 ≤ m) (hm : m ≤ N * (p : ℝ)) :
    (binomial N p).real {j | (j : ℝ) ≤ m / 2} ≤ exp (-(m / 8)) := by
  refine (binomial_real_le_le_rpow_mul_exp (by positivity) (by linarith) hm).trans ?_
  rcases hm0.eq_or_lt with rfl | hm0
  · simp
  -- `2^(m/2) e^(-m/2) = exp (m (log 2 - 1) / 2)`, and `log 2 ≤ 3/4`.
  rw [show m / (m / 2) = 2 by field_simp, rpow_def_of_pos two_pos, ← exp_add]
  refine exp_le_exp.2 ?_
  nlinarith [log_two_lt_d9]

/-- The binomial upper tail at `k` has mass at most `2⁻ᵏ` if the mean is at most `k / 6`. -/
theorem binomial_real_Ici_le_half_pow {n k : ℕ} (p : unitInterval)
    (hk : 6 * (n : ℝ) * (p : ℝ) ≤ k) :
    (binomial n p).real (Ici k) ≤ (1 / 2 : ℝ) ^ k := by
  have ht : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hInt := integrable_map_cast_binomial (n := n) (p := p)
    (fun x : ℝ ↦ exp (log 4 * id x))
  have hbound := measure_ge_le_exp_mul_mgf (μ := Bin(ℝ, n, p)) (X := id) (k : ℝ) ht hInt
  -- Identify the Chernoff event with the binomial upper tail at `k`.
  have hset : {x : ℝ | (k : ℝ) ≤ id x} = Ici (k : ℝ) := by
    ext x
    simp
  have hpre : (fun j : ℕ ↦ (j : ℝ)) ⁻¹' Ici (k : ℝ) = Ici k := by
    ext j
    simp
  have htail : Bin(ℝ, n, p).real {x : ℝ | (k : ℝ) ≤ id x} = (binomial n p).real (Ici k) := by
    simp only [Measure.real]
    rw [hset, Measure.map_apply (by fun_prop) measurableSet_Ici, hpre]
  -- Evaluate the moment generating function at `log 4`.
  have hmgf : mgf id Bin(ℝ, n, p) (log 4) = (1 - (p : ℝ) + (p : ℝ) * 4) ^ n := by
    rw [mgf_id_map_cast_binomial, exp_log (by norm_num : (0 : ℝ) < 4)]
  rw [htail, hmgf] at hbound
  have hbase : 1 - (p : ℝ) + (p : ℝ) * 4 ≤ exp (3 * (p : ℝ)) := by
    simpa only [show 1 - (p : ℝ) + (p : ℝ) * 4 = 3 * (p : ℝ) + 1 by ring]
      using add_one_le_exp (3 * (p : ℝ))
  have hlog : (1 / 2 : ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
  calc
    _ ≤ exp (-log 4 * k) * (1 - (p : ℝ) + (p : ℝ) * 4) ^ n := hbound
    _ ≤ exp (-log 4 * k) * exp (3 * (p : ℝ)) ^ n := by
      gcongr
      linarith [p.property.1]
    _ ≤ exp (-log 4 * k) * exp (log 2 * k) := by
      rw [← exp_natCast_mul]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      apply exp_le_exp.mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hlog) (Nat.cast_nonneg k)]
    _ = (1 / 2 : ℝ) ^ k := by
      rw [← exp_add, ← exp_log (by norm_num : (0 : ℝ) < 1 / 2), ← exp_natCast_mul]
      congr 1
      rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num),
        one_div, log_inv]
      ring

end TauCeti.Probability
