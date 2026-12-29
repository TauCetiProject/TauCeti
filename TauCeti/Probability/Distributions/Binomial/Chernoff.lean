/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Binomial.Basic
public import TauCeti.Probability.Moments.Poisson.Chernoff
public import TauCeti.Probability.Moments.Poisson.MGF
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Chernoff bounds for the binomial law

The moment generating function `(1 - p + p e^s)^N` of `B ~ Bin(N, p)` is at most
`exp (N p (e^s - 1))`, that of the Poisson law of the same mean, for every real `s`; so every
real random variable with law `Bin(ℝ, N, p)` has both Poisson moment bounds
`TauCeti.Probability.HasPoissonUpperMGF` and `TauCeti.Probability.HasPoissonLowerMGF` with
parameter `N p`, and every multiplicative tail bound of `TauCeti.Probability.Moments.Poisson.Tail`
applies to it. The
Chernoff bounds of `TauCeti.Probability.Moments.Poisson.Chernoff` also apply: for real `t`,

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
* `ProbabilityTheory.HasLaw.hasPoissonUpperMGF_map_cast_binomial`,
  `ProbabilityTheory.HasLaw.hasPoissonLowerMGF_map_cast_binomial`: the two Poisson moment bounds
  with parameter `N p` for a random variable with law `Bin(ℝ, N, p)`;
* `TauCeti.Probability.binomial_real_ge_le_rpow_mul_exp`,
  `TauCeti.Probability.binomial_real_le_le_rpow_mul_exp`: the upper and lower Chernoff bounds;
* `TauCeti.Probability.binomial_real_Ici_le_exp_neg`: the upper bound as `e^(-t I_l)`, with the rate
  `I_l = l - 1 - log l`, where `t l` is an upper estimate of the mean;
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

/-- A real random variable with the binomial law `Bin(ℝ, N, p)` has the upper Poisson moment
bound with parameter `N p`. -/
theorem _root_.ProbabilityTheory.HasLaw.hasPoissonUpperMGF_map_cast_binomial {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {N : ℕ} {p : unitInterval}
    (hX : HasLaw X Bin(ℝ, N, p) P) : HasPoissonUpperMGF X (N * p) P :=
  hasPoissonUpperMGF_iff.2 fun s _ ↦ ⟨hX.integrable_exp_mul_map_cast_binomial s, by
    rw [← mgf_id_map hX.aemeasurable, hX.map_eq]; exact mgf_id_map_cast_binomial_le N p s⟩

/-- A real random variable with the binomial law `Bin(ℝ, N, p)` has the lower Poisson moment
bound with parameter `N p`. -/
theorem _root_.ProbabilityTheory.HasLaw.hasPoissonLowerMGF_map_cast_binomial {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {N : ℕ} {p : unitInterval}
    (hX : HasLaw X Bin(ℝ, N, p) P) : HasPoissonLowerMGF X (N * p) P :=
  hasPoissonLowerMGF_iff.2 fun s _ ↦ ⟨hX.integrable_exp_mul_map_cast_binomial s, by
    rw [← mgf_id_map hX.aemeasurable, hX.map_eq]; exact mgf_id_map_cast_binomial_le N p s⟩

/-- An event about the real value of a binomial count has the same mass under `Bin(N, p)` as the
corresponding real event under `Bin(ℝ, N, p)`. -/
private lemma binomial_real_setOf_cast (N : ℕ) (p : unitInterval) {P : ℝ → Prop}
    (hP : MeasurableSet {x | P x}) :
    (binomial N p).real {j : ℕ | P j} = Bin(ℝ, N, p).real {x | P x} := by
  rw [map_measureReal_apply measurable_from_nat hP, preimage_ofPred_eq]

/-- **Chernoff bound for the binomial upper tail.** If `N p ≤ m ≤ t`, then
`P(Bin(N, p) ≥ t) ≤ (m / t)^t e^(t - m)` (real power). -/
theorem binomial_real_ge_le_rpow_mul_exp {N : ℕ} {p : unitInterval} {m t : ℝ}
    (hm : N * (p : ℝ) ≤ m) (hmt : m ≤ t) :
    (binomial N p).real {j | t ≤ (j : ℝ)} ≤ (m / t) ^ t * exp (t - m) := by
  rw [binomial_real_setOf_cast N p (P := (t ≤ ·)) measurableSet_Ici]
  -- The general bound is stated for the random variable `id`, whose value at `x` is `x`.
  refine measureReal_ge_le_rpow_mul_exp_of_mgf_le (X := id)
    ((mul_nonneg N.cast_nonneg p.property.1).trans hm) hmt
    (fun s _ ↦ integrable_map_cast_binomial _) fun s hs ↦ ?_
  refine (mgf_id_map_cast_binomial_le N p s).trans (exp_le_exp.2 ?_)
  gcongr
  linarith [one_le_exp hs]

/-- **Chernoff bound for the binomial lower tail.** If `0 ≤ t ≤ m ≤ N p`, then
`P(Bin(N, p) ≤ t) ≤ (m / t)^t e^(t - m)` (real power); for `t = 0` the bound is `e^(-m)`. -/
theorem binomial_real_le_le_rpow_mul_exp {N : ℕ} {p : unitInterval} {m t : ℝ}
    (ht : 0 ≤ t) (htm : t ≤ m) (hm : m ≤ N * (p : ℝ)) :
    (binomial N p).real {j | (j : ℝ) ≤ t} ≤ (m / t) ^ t * exp (t - m) := by
  rw [binomial_real_setOf_cast N p (P := (· ≤ t)) measurableSet_Iic]
  -- The general bound is stated for the random variable `id`, whose value at `x` is `x`.
  refine measureReal_le_le_rpow_mul_exp_of_mgf_le (X := id) ht htm
    (fun s _ ↦ integrable_map_cast_binomial _) fun s hs ↦ ?_
  refine (mgf_id_map_cast_binomial_le N p s).trans (exp_le_exp.2 ?_)
  exact mul_le_mul_of_nonpos_right hm (by linarith [exp_le_one_iff.2 hs])

/-- **Binomial upper tail in rate form.** If the mean `N p` is at most `t l` with `l ≤ 1`, then
`P(Bin(N, p) ≥ t) ≤ e^(-t I_l)`, where `I_l = l - 1 - log l`. -/
theorem binomial_real_Ici_le_exp_neg {N t : ℕ} {p : unitInterval} {l : ℝ} (hl : l ≤ 1)
    (hm : N * (p : ℝ) ≤ t * l) :
    (binomial N p).real (Ici t) ≤ exp (-(t * (l - 1 - log l))) := by
  rcases lt_or_ge l 0 with hl0 | hl0
  · -- A negative `l` forces `t = 0`, where the bound is `1`.
    have ht : (t : ℝ) = 0 := by
      nlinarith [t.cast_nonneg (α := ℝ), mul_nonneg (N.cast_nonneg (α := ℝ)) p.property.1]
    simp [ht]
  have hset : Ici t = {j : ℕ | (t : ℝ) ≤ j} := by ext; simp
  rw [hset]
  exact (binomial_real_ge_le_rpow_mul_exp hm (mul_le_of_le_one_right t.cast_nonneg hl)).trans
    (mul_div_rpow_mul_exp_le_exp_neg hl0 t.cast_nonneg)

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
  have hset : {j : ℕ | (k : ℝ) ≤ j} = Ici k := by
    ext j
    simp
  have h := binomial_real_ge_le_rpow_mul_exp (N := n) (p := p) (m := k / 6) (t := k) (by linarith)
    (by linarith [k.cast_nonneg (α := ℝ)])
  rw [hset] at h
  refine h.trans ?_
  rcases k.eq_zero_or_pos with rfl | hk0
  · simp
  -- `(1/6)^k e^(5k/6) = ((1/6) e^(5/6))^k`, and `e^(5/6) ≤ e < 3`.
  have hk0' : (k : ℝ) ≠ 0 := by positivity
  rw [show (k : ℝ) / 6 / k = 1 / 6 by field_simp, rpow_natCast,
    show (k : ℝ) - k / 6 = k * (5 / 6) by ring, exp_natCast_mul, ← mul_pow]
  gcongr
  have h56 := exp_le_exp.2 (show (5 / 6 : ℝ) ≤ 1 by norm_num)
  linarith [exp_one_lt_d9]

end TauCeti.Probability
