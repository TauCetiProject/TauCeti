/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Probability.MarkovChain.BatchMeans
import TauCeti.Probability.MarkovChain.Examples.TwoState.AsymptoticVariance

/-!
# Examples: the batch-means estimator

* On the path `0, 1, 1, 1, …` with values `f 0 = 0`, `f 1 = 1`, two batches of length two have
  means `1/2` and `1`, and the estimator is `1/4`.
* Along a path on which `f` alternates between two values, as for the chain that exchanges two
  states, all batches of even length have the same mean and the estimator is `0`. This is the
  asymptotic variance of that chain, which is irreducible but periodic.
* For the two-state chain that leaves `false` with probability `p ∈ (0, 1]` and `true` with
  probability `q ∈ (0, 1]`, the estimator converges in probability to
  `p q (2 - p - q) / (p + q) ^ 3` for the indicator of `false`.
-/

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability

namespace TauCeti.Examples.BatchMeans

example : batchMeansVariance (fun x : ℝ ↦ x) 2 2 (fun j ↦ if j = 0 then 0 else 1) = 1 / 4 := by
  rw [batchMeansVariance_eq_div_mul_sum]
  norm_num [sum_range_succ]

-- Batches of even length of an alternating sequence have equal means.
example (u v : ℝ) (a b : ℕ) :
    batchMeansVariance (fun x : ℝ ↦ x) a (2 * b) (fun j ↦ if Even j then u else v) = 0 := by
  have h (k : ℕ) :
      ∑ i ∈ range (2 * b), (if Even (k * (2 * b) + i) then u else v) = b * (u + v) := by
    simp only [Nat.even_add, (even_two_mul b).mul_left k, true_iff]
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih]
      simp
      ring
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact batchMeansVariance_of_le_one _ zero_le_one _ _
  rw [batchMeansVariance_eq_div_mul_sum]
  simp only [h, sum_const, card_range, nsmul_eq_mul]
  have ha' : (a : ℝ) ≠ 0 := by positivity
  simp [mul_div_cancel_left₀ _ ha']

-- The two-state chain, for the indicator of `false` and any growth of the two sequences.
example {p q : unitInterval} (hp : p ≠ 0) (hq : q ≠ 0) (ν : Measure Bool) [IsProbabilityMeasure ν]
    {a b : ℕ → ℕ} (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop) :
    TendstoInMeasure (markovChainLaw ν (twoStateChain p q))
      (fun i ω ↦ batchMeansVariance (fun x ↦ bif x then 0 else 1) (a i) (b i) ω) atTop
      fun _ ↦ p * q * (2 - p - q) / (p + q) ^ 3 := by
  have := (twoStateChain_isIrreducible_iff p q).2 ⟨hp, hq⟩
  simpa using tendstoInMeasure_batchMeansVariance (twoStateChain_invariant_twoStateEquilibrium p q)
    ν (fun x ↦ bif x then 0 else 1) ha hb

end TauCeti.Examples.BatchMeans
