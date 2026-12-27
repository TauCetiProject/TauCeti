/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.EvolutionaryAlgorithm.ElitistKernel
public import TauCeti.Probability.MarkovChain.MeanHittingTime.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.SpecialFunctions.Exp.BinomialApproximation
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.InformationTheory.Hamming
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.EvolutionaryAlgorithm.HammingBound

/-!
# Lower bounds for the time to reach a target by standard bit mutation

The elitist chain with standard bit mutation flips each bit of a string of length `n`
independently with probability `p` and keeps the result when the objective does not decrease.
Whatever the objective, a bit that differs from the target `z` and is never flipped stays wrong.
A fixed bit is not flipped during `t` steps with probability `(1 - p) ^ t`, so from a string at
Hamming distance `d` from `z` the chain has reached `z` by time `t` with probability at most
`(1 - (1 - p) ^ t) ^ d`. From a uniform start each bit is wrong with probability `1/2`, and
the average of this bound is `(1 - (1 - p) ^ t / 2) ^ n`.

For `0 < p < 1`, `n ≥ 1` and `t` up to `(1 - p) / p * log (n / 2)` the last bound is at most
`exp (-1)`, and Markov's inequality turns it into a lower bound for the mean time. At rate `1/n`
this is `(1 - exp (-1)) * (n - 1) * log (n / 2)`: from a uniform start no single target is reached
in mean time of smaller order than `n log n`, whatever the objective.

## Main results

Here `T` is the first time, counting time zero, at which the chain is at the target `z`.

* `TauCeti.hittingTime_le_prob_dirac_le`: `ℙ_x(T ≤ t) ≤ (1 - (1 - p) ^ t) ^ hammingDist x z`.
* `TauCeti.hittingTime_le_prob_le`: `ℙ(T ≤ t) ≤ (1 - (1 - p) ^ t / 2) ^ n` from a uniform start.
* `TauCeti.hittingTime_le_prob_le_exp`: `ℙ(T ≤ t) ≤ exp (-(n / 2) ^ ε)` from a uniform start, for
  `n ≠ 0`, `p < 1` and `p * t ≤ (1 - ε) * ((1 - p) * log (n / 2))`.
* `TauCeti.le_meanHittingTime_elitistKernel_bitFlipMask`: for `n ≠ 0` the mean of `T` from a
  uniform start is at least `(1 - exp (-1)) * L` whenever `p * L ≤ (1 - p) * log (n / 2)`.
* `TauCeti.meanHittingTime_ge_of_bitFlip`: for `p ≤ 1/n` it is at least
  `(1 - exp (-1)) * (n - 1) * log (n / 2)`.

## References

* B. Doerr, *Probabilistic tools for the analysis of randomized optimization heuristics*,
  arXiv:1801.06733v6 (2021), Theorem 1.9.4 and its proof. The source treats the rate `1/n` and the
  time to reach the unique global maximum of the objective. Here the rate and the target are
  arbitrary, and the objective may take values in any type with a decidable relation `≤`. We argue
  by induction on the time through the first step of the chain, not on the masks of a whole run.
  The exponential bound has `(n / 2) ^ ε` in the exponent. The source has `n ^ ε`, with which it
  is false for `ε = 1` and `t = 0`, as an example below shows. The bounds for the mean are not
  stated in the source.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace TauCeti

variable {n : ℕ} {β : Type*} [LE β] [DecidableLE β]

/-! ### The probability of reaching the target by a given time -/

/-- The probability that a bit is flipped at least once in `t` steps lies in `[0, 1]`. -/
private theorem one_sub_one_sub_pow_mem_Icc (p : unitInterval) (t : ℕ) :
    1 - (1 - (p : ℝ)) ^ t ∈ Set.Icc (0 : ℝ) 1 := by
  simpa using (unitInterval.symm (unitInterval.symm p ^ t)).property

/-- The mean of `a ^ hammingDist x z` is the same as a lower integral and as a real integral. -/
private theorem lintegral_ofReal_pow_hammingDist (μ : Measure (Fin n → Bool)) [IsFiniteMeasure μ]
    {a : ℝ} (ha : 0 ≤ a) (z : Fin n → Bool) :
    ∫⁻ x, ENNReal.ofReal (a ^ hammingDist x z) ∂μ =
      ENNReal.ofReal (∫ x, a ^ hammingDist x z ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal .of_finite (ae_of_all _ fun _ ↦ pow_nonneg ha _)).symm

/-- **Lower tail from a fixed start.** For every objective `f`, every target `z` and every mutation
rate `p`, the elitist chain with standard bit mutation started at `x` has reached `z` by time `t`
with probability at most `(1 - (1 - p) ^ t) ^ hammingDist x z`, the probability that each bit
in which `x` and `z` differ is flipped at least once in `t` steps. -/
theorem hittingTime_le_prob_dirac_le (f : (Fin n → Bool) → β) (x z : Fin n → Bool)
    (p : unitInterval) (t : ℕ) :
    markovChainLaw (Measure.dirac x) (elitistKernel f (bitFlipMask n p))
        {ω | Function.hittingAfter ω {z} 0 ≤ t} ≤
      ENNReal.ofReal ((1 - (1 - (p : ℝ)) ^ t) ^ hammingDist x z) := by
  induction t generalizing x with
  | zero =>
    obtain rfl | hx := eq_or_ne x z
    · simpa using prob_le_one
    refine le_of_eq_of_le ?_ zero_le
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [markovChainLaw_dirac_ae_apply_zero (elitistKernel f (bitFlipMask n p)) x]
      with ω hω
    rw [Nat.cast_zero, ← WithTop.coe_zero, Function.hittingAfter_le_iff]
    simpa [hω] using hx
  | succ t ih =>
    obtain rfl | hx := eq_or_ne x z
    · simpa using prob_le_one
    have ha := one_sub_one_sub_pow_mem_Icc p t
    rw [Nat.cast_add_one,
      markovChainLaw_dirac_hittingAfter_le_add_one_of_notMem (measurableSet_singleton z) hx]
    calc
      _ ≤ ∫⁻ y, ENNReal.ofReal ((1 - (1 - (p : ℝ)) ^ t) ^ hammingDist y z)
            ∂elitistKernel f (bitFlipMask n p) x := lintegral_mono ih
      _ = ENNReal.ofReal (∫ y, (1 - (1 - (p : ℝ)) ^ t) ^ hammingDist y z
            ∂elitistKernel f (bitFlipMask n p) x) := lintegral_ofReal_pow_hammingDist _ ha.1 z
      _ ≤ _ := ENNReal.ofReal_le_ofReal (integral_pow_hammingDist_elitistKernel_le f x z p ha)
      _ = _ := by congr 2; ring

/-- **Lower tail from a uniform start.** For every objective `f`, every target `z` and every
mutation rate `p`, the elitist chain with standard bit mutation started from the uniform law has
reached `z` by time `t` with probability at most `(1 - (1 - p) ^ t / 2) ^ n`. -/
theorem hittingTime_le_prob_le (f : (Fin n → Bool) → β) (z : Fin n → Bool)
    (p : unitInterval) (t : ℕ) :
    markovChainLaw (uniformOn Set.univ) (elitistKernel f (bitFlipMask n p))
        {ω | Function.hittingAfter ω {z} 0 ≤ t} ≤
      ENNReal.ofReal ((1 - (1 - (p : ℝ)) ^ t / 2) ^ n) := by
  rw [Measure.markovChainLaw_eq_comp, Measure.bind_apply
    (measurableSet_le (measurable_hittingAfter_coord (measurableSet_singleton z) 0)
      measurable_const) (Kernel.aemeasurable _)]
  simp only [Kernel.markovChainKernel_apply]
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal ((1 - (1 - (p : ℝ)) ^ t) ^ hammingDist x z)
          ∂uniformOn (Set.univ : Set (Fin n → Bool)) :=
      lintegral_mono fun x ↦ hittingTime_le_prob_dirac_le f x z p t
    _ = ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹ * (1 + (1 - (1 - (p : ℝ)) ^ t)) ^ n) := by
      rw [lintegral_ofReal_pow_hammingDist _ (one_sub_one_sub_pow_mem_Icc p t).1,
        integral_uniformOn_univ, sum_pow_hammingDist_eq]
      simp
    _ = _ := by
      rw [← inv_pow, ← mul_pow]
      congr 2
      ring

/-- **Exponential lower tail from a uniform start.** Let `n ≠ 0`, let the mutation rate satisfy
`p < 1`, and let `p * t ≤ (1 - ε) * ((1 - p) * log (n / 2))` for a real number `ε`. Then for every
objective `f` and every target `z`, the elitist chain with standard bit mutation started from the
uniform law has reached `z` by time `t` with probability at most `exp (-(n / 2) ^ ε)`. For `n ≥ 2`
and rate `1/n` the condition on `t` is `t ≤ (1 - ε) * ((n - 1) * log (n / 2))`. -/
theorem hittingTime_le_prob_le_exp (hn : n ≠ 0) (f : (Fin n → Bool) → β) (z : Fin n → Bool)
    {p : unitInterval} (hp : (p : ℝ) < 1) {ε : ℝ} {t : ℕ}
    (ht : (p : ℝ) * t ≤ (1 - ε) * ((1 - p) * Real.log (n / 2))) :
    markovChainLaw (uniformOn Set.univ) (elitistKernel f (bitFlipMask n p))
        {ω | Function.hittingAfter ω {z} 0 ≤ t} ≤
      ENNReal.ofReal (Real.exp (-(n / 2 : ℝ) ^ ε)) := by
  refine (hittingTime_le_prob_le f z p t).trans (ENNReal.ofReal_le_ofReal ?_)
  have hn2 : 0 < (n / 2 : ℝ) := by positivity
  have hq : 0 < 1 - (p : ℝ) := sub_pos.2 hp
  -- A fixed bit is never flipped with probability at least `(n / 2) ^ (ε - 1)`.
  have hstay : (n / 2 : ℝ) ^ (ε - 1) ≤ (1 - (p : ℝ)) ^ t := by
    refine le_trans ?_ (Real.exp_neg_mul_div_one_sub_le_one_sub_pow hp t)
    rw [Real.rpow_def_of_pos hn2, Real.exp_le_exp, le_neg, ← mul_div_assoc, div_le_iff₀ hq]
    linarith
  calc
    (1 - (1 - (p : ℝ)) ^ t / 2) ^ n ≤ Real.exp (-((1 - (p : ℝ)) ^ t / 2)) ^ n :=
      pow_le_pow_left₀ (by linarith [(one_sub_one_sub_pow_mem_Icc p t).1])
        (Real.one_sub_le_exp_neg _) n
    _ = Real.exp (-(n / 2 * (1 - (p : ℝ)) ^ t)) := by
      rw [← Real.exp_natCast_mul]
      ring_nf
    _ ≤ Real.exp (-(n / 2 * (n / 2 : ℝ) ^ (ε - 1))) := by gcongr
    _ = _ := by rw [Real.rpow_sub_one hn2.ne', mul_div_cancel₀ _ hn2.ne']

/-! ### The mean time to reach the target -/

/-- **Lower bound for the mean time, at every mutation rate.** Let `n ≠ 0`, let `p` be the mutation
rate and let `L` be a real number with `p * L ≤ (1 - p) * log (n / 2)`. Then for every objective `f`
and every target `z`, the mean time in which the elitist chain with standard bit mutation reaches
`z` from the uniform law is at least `(1 - exp (-1)) * L`. For `p > 0` the largest such `L` is
`(1 - p) / p * log (n / 2)`. For `p = 0` and `n ≥ 2` every `L` is allowed, and the mean is `⊤`. -/
theorem le_meanHittingTime_elitistKernel_bitFlipMask (hn : n ≠ 0) (f : (Fin n → Bool) → β)
    (z : Fin n → Bool) {p : unitInterval} {L : ℝ}
    (hL : (p : ℝ) * L ≤ (1 - p) * Real.log (n / 2)) :
    ENNReal.ofReal ((1 - Real.exp (-1)) * L) ≤
      (elitistKernel f (bitFlipMask n p)).meanHittingTime (uniformOn Set.univ) {z} := by
  obtain hL0 | hL0 := le_or_gt L 0
  · simp [ENNReal.ofReal_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (Real.one_sub_exp_neg_pos one_pos).le hL0)]
  have hp : (p : ℝ) < 1 := (unitInterval.le_one p).lt_of_ne fun h ↦ by
    rw [h] at hL
    linarith
  set P := markovChainLaw (uniformOn Set.univ) (elitistKernel f (bitFlipMask n p))
  have hhit : P {ω | Function.hittingAfter ω {z} 0 ≤ ⌊L⌋₊} ≤ ENNReal.ofReal (Real.exp (-1)) := by
    have ht : (p : ℝ) * ⌊L⌋₊ ≤ (1 - 0) * ((1 - p) * Real.log (n / 2)) :=
      calc (p : ℝ) * ⌊L⌋₊ ≤ p * L :=
            mul_le_mul_of_nonneg_left (Nat.floor_le hL0.le) (unitInterval.nonneg p)
        _ ≤ _ := by rwa [sub_zero, one_mul]
    simpa only [Real.rpow_zero] using hittingTime_le_prob_le_exp hn f z hp ht
  have hmiss : ENNReal.ofReal (1 - Real.exp (-1)) ≤
      P {ω | ⌊L⌋₊ < Function.hittingAfter ω {z} 0} := by
    rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]
    refine (tsub_le_tsub_left hhit 1).trans_eq ?_
    rw [← prob_compl_eq_one_sub (measurableSet_le
      (measurable_hittingAfter_coord (measurableSet_singleton z) 0) measurable_const)]
    simp only [Set.compl_ofPred, not_le]
  calc
    _ ≤ (⌊L⌋₊ + 1) * P {ω | ⌊L⌋₊ < Function.hittingAfter ω {z} 0} := by
      rw [mul_comm, ENNReal.ofReal_mul hL0.le]
      gcongr
      rw [← Nat.cast_add_one, ENNReal.ofReal_le_natCast, Nat.cast_add_one]
      exact (Nat.lt_floor_add_one L).le
    _ ≤ _ := Kernel.add_one_mul_markovChainLaw_lt_hittingAfter_le_meanHittingTime
      (measurableSet_singleton z) _ _

/-- **Lower bound for the mean time, at rate at most `1/n`.** For every objective `f`, every target
`z` and every mutation rate `p ≤ 1/n`, in particular for `p = 1/n`, the mean time in which the
elitist chain with standard bit mutation reaches `z` from the uniform law is at least
`(1 - exp (-1)) * (n - 1) * log (n / 2)`. For `n ≤ 2` this bound is `0`. -/
theorem meanHittingTime_ge_of_bitFlip (f : (Fin n → Bool) → β) (z : Fin n → Bool)
    {p : unitInterval} (hp : (p : ℝ) ≤ 1 / n) :
    ENNReal.ofReal ((1 - Real.exp (-1)) * (n - 1) * Real.log (n / 2)) ≤
      (elitistKernel f (bitFlipMask n p)).meanHittingTime (uniformOn Set.univ) {z} := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hn)
  rw [mul_assoc]
  obtain hlog | hlog := le_or_gt (Real.log (n / 2)) 0
  · simp [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
      (Real.one_sub_exp_neg_pos one_pos).le
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hn1) hlog))]
  refine le_meanHittingTime_elitistKernel_bitFlipMask hn f z ?_
  rw [← mul_assoc]
  gcongr
  linarith [(le_div_iff₀ (zero_lt_one.trans_le hn1)).1 hp]

/-! ### Examples -/

/-- The exponential tail at rate `1/n`, with the time bound of the source. -/
example (hn : 2 ≤ n) (f : (Fin n → Bool) → β) (z : Fin n → Bool) (p : unitInterval)
    (hp : (p : ℝ) = 1 / n) {ε : ℝ} {t : ℕ}
    (ht : t ≤ (1 - ε) * ((n - 1) * Real.log (n / 2))) :
    markovChainLaw (uniformOn Set.univ) (elitistKernel f (bitFlipMask n p))
        {ω | Function.hittingAfter ω {z} 0 ≤ t} ≤
      ENNReal.ofReal (Real.exp (-(n / 2 : ℝ) ^ ε)) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  refine hittingTime_le_prob_le_exp (by omega) f z
    (by rw [hp, one_div]; exact inv_lt_one_of_one_lt₀ hn1) ?_
  rw [hp, one_div, inv_mul_le_iff₀ (by positivity)]
  refine ht.trans_eq ?_
  field

/-- At time `0` the bound `(1 - (1 - p) ^ t / 2) ^ n` is attained: it is `2 ^ (-n)`, the
probability of starting at the target. -/
example (f : (Fin n → Bool) → β) (z : Fin n → Bool) (p : unitInterval) :
    markovChainLaw (uniformOn Set.univ) (elitistKernel f (bitFlipMask n p))
        {ω | Function.hittingAfter ω {z} 0 ≤ (0 : ℕ)} =
      ENNReal.ofReal ((1 - (1 - (p : ℝ)) ^ 0 / 2) ^ n) := by
  have hset : {ω : ℕ → Fin n → Bool | Function.hittingAfter ω {z} 0 ≤ (0 : ℕ)} =
      (fun ω ↦ ω 0) ⁻¹' {z} := by
    ext ω
    rw [Set.mem_ofPred_eq, Nat.cast_zero, ← WithTop.coe_zero, Function.hittingAfter_le_iff]
    simp
  rw [hset, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton z),
    markovChainLaw_map_eval_zero, uniformOn_univ, Measure.count_singleton]
  norm_num [ENNReal.ofReal_pow, ENNReal.ofReal_div_of_pos, ENNReal.inv_pow]

/-- With `n ^ ε` in place of `(n / 2) ^ ε` the exponential bound is false for `ε = 1` and `t = 0`:
the probability `2 ^ (-n)` of starting at the target is larger than `exp (-n)`. -/
example (hn : n ≠ 0) : Real.exp (-(n : ℝ) ^ (1 : ℝ)) < (1 / 2 : ℝ) ^ n := by
  rw [Real.rpow_one, ← mul_neg_one, Real.exp_natCast_mul]
  exact pow_lt_pow_left₀ Real.exp_neg_one_lt_half (Real.exp_pos _).le hn

/-- For strings of length `3` the bound for the mean time at rate `1/n` is less than `1`. -/
example : (1 - Real.exp (-1)) * (3 - 1) * Real.log (3 / 2) < 1 := by
  have h := Real.log_lt_sub_one_of_pos (x := 3 / 2) (by norm_num) (by norm_num)
  have hlog : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  linarith [mul_pos (Real.exp_pos (-1)) hlog]

end TauCeti
