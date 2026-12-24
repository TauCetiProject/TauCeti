/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Bandit.Stochastic
public import TauCeti.Probability.Bandit.WeightedNoise
import TauCeti.Analysis.Real.Sqrt
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Moments.SubGamma

/-!
# The first rewards of a bandit arm

The sum `prefixSum a m t` stops accumulating rewards after the first `m` plays of arm `a`.
Its centered counterpart `prefixNoise` subtracts the mean once for each play actually
observed. The cap gives a deterministic bound on the sum of squared weights in
`hasSubgaussianMGF_weightedNoise`, even when the policy chooses arms adaptively.

The difference of two such noises controls comparisons in explore-then-commit, and
`measureReal_prefixSum_le_prefixSum_le` bounds the probability that the first rewards rank
two arms against the order of their means. For
confidence indices, a union bound over positive pull counts gives one-sided bounds on
the empirical mean simultaneously at all times up to a fixed horizon. The strict tail
bound `TauCeti.HasSubgammaMGF.measureReal_gt_sqrt_add_le` at scale zero also covers
arms with variance proxy zero.

See T. Lattimore and C. Szepesvári, *Bandit Algorithms* (2020), Corollary 5.5 and
inequality (7.7). Compare the empirical mean bounds in Lean Machine Learning,
`LeanMachineLearning/Online/Bandit/Concentration.lean`, for positive variance proxies.
Here the estimates hold directly under the law of the interaction.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Bandit

variable {ι : Type*} [DecidableEq ι]

section Statistics

/-- The sum of the first `m` rewards of arm `a` observed strictly before round `t`. -/
def prefixSum (a : ι) (m t : ℕ) (ω : ℕ → ι × ℝ) : ℝ :=
  ∑ s ∈ range t, if (ω s).1 = a ∧ pullCount a s ω < m then (ω s).2 else 0

/-- A round contributes exactly when it plays `a` and fewer than `m` earlier rounds did. -/
theorem prefixSum_def (a : ι) (m t : ℕ) (ω : ℕ → ι × ℝ) :
    prefixSum a m t ω =
      ∑ s ∈ range t, if (ω s).1 = a ∧ pullCount a s ω < m then (ω s).2 else 0 :=
  (rfl)

variable {a : ι} {m t u : ℕ} {ω : ℕ → ι × ℝ}

/-- An empty prefix contains no rewards. -/
@[simp]
theorem prefixSum_zero_left : prefixSum a 0 t ω = 0 := by
  simp [prefixSum_def]

/-- No rewards have been observed before round zero. -/
@[simp]
theorem prefixSum_zero_right : prefixSum a m 0 ω = 0 := by
  simp [prefixSum_def]

/-- The update of the capped sum after one more round. -/
theorem prefixSum_succ :
    prefixSum a m (t + 1) ω = prefixSum a m t ω +
      if (ω t).1 = a ∧ pullCount a t ω < m then (ω t).2 else 0 := by
  rw [prefixSum_def, sum_range_succ, prefixSum_def]

/-- The number of rewards included in the prefix, even when the cap has not been reached. -/
theorem card_filter_pullCount_lt (a : ι) (m t : ℕ) (ω : ℕ → ι × ℝ) :
    #{s ∈ range t | (ω s).1 = a ∧ pullCount a s ω < m} = min m (pullCount a t ω) := by
  rw [card_filter]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, ih, pullCount_succ]
    grind

/-- Until the cap is reached the prefix is the entire observed reward sum of the arm. -/
theorem prefixSum_eq_empMean_mul_pullCount (h : pullCount a t ω ≤ m) :
    prefixSum a m t ω = empMean a t ω * pullCount a t ω := by
  simp only [empMean_mul_pullCount, phaseSum_def, ← range_eq_Ico, prefixSum_def, ← sum_filter]
  refine sum_congr (eq_of_subset_of_card_le (monotone_filter_right _ fun _ _ hx ↦ hx.1) ?_)
    (by simp)
  rw [card_filter_pullCount_lt, min_eq_right h]
  simp only [range_eq_Ico, pullCount_eq_phaseCount, phaseCount_def, le_refl]

/-- Once the arm has been played `m` times its prefix is unchanged by later rounds. -/
theorem prefixSum_eq_of_le_pullCount (htu : t ≤ u) (h : m ≤ pullCount a t ω) :
    prefixSum a m t ω = prefixSum a m u ω := by
  simp only [prefixSum_def, ← sum_filter]
  refine sum_congr (eq_of_subset_of_card_le (filter_subset_filter _ (range_mono htu)) ?_)
    (by simp)
  rw [card_filter_pullCount_lt, card_filter_pullCount_lt, min_eq_left h]
  exact min_le_left _ _

/-- The prefix sum is measurable on the trajectory space. -/
@[fun_prop]
theorem measurable_prefixSum [MeasurableSpace ι] [MeasurableSingletonClass ι] (a : ι) (m t : ℕ) :
    Measurable (prefixSum a m t) := by
  unfold prefixSum
  refine (range t).measurable_sum fun s _ ↦ Measurable.ite ?_ (by fun_prop) measurable_const
  exact ((measurable_fst.comp (measurable_pi_apply s)) (measurableSet_singleton a)).inter
    (measurableSet_lt (measurable_pullCount a s) measurable_const)

/-- Only rounds strictly before `t` enter the prefix at time `t`. -/
theorem dependsOn_prefixSum (a : ι) (m t : ℕ) :
    DependsOn (prefixSum a m t) (Set.Iio t) := by
  intro ω ω' h
  rw [prefixSum_def, prefixSum_def]
  refine sum_congr rfl fun s hs ↦ ?_
  have hst := mem_range.mp hs
  rw [h s hst, (dependsOn_pullCount a s).mono (Set.Iio_subset_Iio hst.le) h]

end Statistics

/-- Sum of centered rewards in the first `m` plays of `a` before round `t`. -/
def prefixNoise (ν : ι → ProbabilityMeasure ℝ) (a : ι) (m t : ℕ) (ω : ℕ → ι × ℝ) : ℝ :=
  ∑ s ∈ range t, if (ω s).1 = a ∧ pullCount a s ω < m then (ω s).2 - mean ν a else 0

section Noise

variable (ν : ι → ProbabilityMeasure ℝ) (a : ι) (m t : ℕ) (ω : ℕ → ι × ℝ)

/-- The centered prefix counts the same rounds as the reward prefix. -/
theorem prefixNoise_def :
    prefixNoise ν a m t ω =
      ∑ s ∈ range t, if (ω s).1 = a ∧ pullCount a s ω < m then (ω s).2 - mean ν a else 0 :=
  (rfl)

/-- Centering subtracts the mean for each reward actually observed, up to the cap. -/
theorem prefixNoise_eq_sub :
    prefixNoise ν a m t ω = prefixSum a m t ω - min m (pullCount a t ω) * mean ν a := by
  simp only [prefixNoise_def, prefixSum_def, ← sum_filter, sum_sub_distrib, sum_const,
    nsmul_eq_mul, card_filter_pullCount_lt]

/-- The centered empty prefix vanishes. -/
@[simp]
theorem prefixNoise_zero_left : prefixNoise ν a 0 t ω = 0 := by
  simp [prefixNoise_eq_sub]

/-- No noise has been observed before round zero. -/
@[simp]
theorem prefixNoise_zero_right : prefixNoise ν a m 0 ω = 0 := by
  simp [prefixNoise_eq_sub]

end Noise

section Weights

-- The arm argument is a candidate. Only its earlier pull count is read from the trajectory.
private def prefixWeight (a : ι) (m s : ℕ) (ω : ℕ → ι × ℝ) (i : ι) : ℝ :=
  if i = a ∧ pullCount a s ω < m then 1 else 0

private lemma measurable_prefixWeight [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (a : ι) (m s : ℕ) (i : ι) : Measurable fun ω ↦ prefixWeight a m s ω i := by
  by_cases hi : i = a
  · simp only [prefixWeight, hi, true_and]
    exact Measurable.ite (measurableSet_lt (measurable_pullCount a s) measurable_const)
      measurable_const measurable_const
  · simp [prefixWeight, hi]

private lemma dependsOn_prefixWeight (a : ι) (m s : ℕ) (i : ι) :
    DependsOn (fun ω ↦ prefixWeight a m s ω i) (Set.Iio s) := by
  intro ω ω' h
  simp only [prefixWeight, dependsOn_pullCount a s h]

private lemma sum_sq_prefixWeight_le (a : ι) (m n : ℕ) (ω : ℕ → ι × ℝ) :
    ∑ s ∈ range n, prefixWeight a m s ω (ω s).1 ^ 2 ≤ (m : ℝ) := by
  simp only [prefixWeight, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0), Finset.sum_boole,
    card_filter_pullCount_lt]
  exact_mod_cast min_le_left _ _

private lemma prefixNoise_eq_sum_weightedNoise (ν : ι → ProbabilityMeasure ℝ) (a : ι)
    (m n : ℕ) (ω : ℕ → ι × ℝ) :
    prefixNoise ν a m n ω =
      ∑ s ∈ range n, prefixWeight a m s ω (ω s).1 * ((ω s).2 - mean ν (ω s).1) := by
  rw [prefixNoise_def]
  refine sum_congr rfl fun s _ ↦ ?_
  by_cases ha : (ω s).1 = a <;> simp [prefixWeight, ha, ite_mul]

end Weights

section Concentration

variable [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    (ν : ι → ProbabilityMeasure ℝ) (π : Policy ι) {c : ℝ≥0} (a : ι)
    (ha : HasSubgaussianMGF (fun x ↦ x - mean ν a) c (ν a : Measure ℝ))

include ha

/-- The centered rewards from at most the first `m` plays have variance proxy `c * m`
under any policy. Only the reward law of arm `a` needs a sub-Gaussian bound. -/
theorem hasSubgaussianMGF_prefixNoise (m n : ℕ) :
    HasSubgaussianMGF (prefixNoise ν a m n) (c * m) (banditLaw ν π) := by
  rw [banditLaw_def]
  refine (hasSubgaussianMGF_weightedNoise (rewardKernel ν) π (m := mean ν) (s := {a})
    (g := prefixWeight a m) (c := c) (V := m) ?_ n
    (fun s _ ↦ measurable_prefixWeight a m s) (fun s _ ↦ dependsOn_prefixWeight a m s)
    ?_ ?_).congr (.of_forall fun ω ↦ (prefixNoise_eq_sum_weightedNoise ν a m n ω).symm)
  · simpa only [Set.forall_mem_singleton, rewardKernel_apply] using ha
  · intro s _ ω i hi
    rw [Set.mem_singleton_iff] at hi
    simp [prefixWeight, hi]
  · exact .of_forall fun ω ↦ by simpa using sum_sq_prefixWeight_le a m n ω

/-- The difference of two centered prefixes has variance proxy `c * (2 * m)` even
though the policy may couple the two pull counts. -/
theorem hasSubgaussianMGF_prefixNoise_sub (b : ι)
    (hb : HasSubgaussianMGF (fun x ↦ x - mean ν b) c (ν b : Measure ℝ)) (m n : ℕ) :
    HasSubgaussianMGF (fun ω ↦ prefixNoise ν a m n ω - prefixNoise ν b m n ω)
      (c * (2 * m)) (banditLaw ν π) := by
  rw [banditLaw_def]
  let g := fun s ω i ↦ prefixWeight a m s ω i - prefixWeight b m s ω i
  refine (hasSubgaussianMGF_weightedNoise (rewardKernel ν) π (m := mean ν) (s := {a, b})
    (g := g) (c := c) (V := 2 * m) ?_ n ?_ ?_ ?_ ?_).congr ?_
  · simpa only [Set.forall_mem_insert, Set.forall_mem_singleton, rewardKernel_apply]
      using And.intro ha hb
  · exact fun s _ i ↦ (measurable_prefixWeight a m s i).sub (measurable_prefixWeight b m s i)
  · intro s _ i ω ω' h
    exact congrArg₂ (· - ·) (dependsOn_prefixWeight a m s i h) (dependsOn_prefixWeight b m s i h)
  · intro s _ ω i hi
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hi
    simp [g, prefixWeight, hi.1, hi.2]
  · refine .of_forall fun ω ↦ ?_
    rw [NNReal.coe_mul, NNReal.coe_two, NNReal.coe_natCast, two_mul]
    refine le_trans ?_ (add_le_add (sum_sq_prefixWeight_le a m n ω)
      (sum_sq_prefixWeight_le b m n ω))
    rw [← sum_add_distrib]
    refine sum_le_sum fun s _ ↦ ?_
    unfold g prefixWeight
    split_ifs <;> norm_num
  · refine .of_forall fun ω ↦ ?_
    simp only [g, sub_mul, sum_sub_distrib, prefixNoise_eq_sum_weightedNoise]

/-- Upper tail for the first `m` rewards, on trajectories which reach `m` plays. -/
theorem measureReal_le_prefixSum_sub_le (m n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (banditLaw ν π).real {ω | m ≤ pullCount a n ω ∧
      ε ≤ prefixSum a m n ω - m * mean ν a} ≤ Real.exp (-ε ^ 2 / (2 * c * m)) := by
  have h := (hasSubgaussianMGF_prefixNoise ν π a ha m n).measure_ge_le hε
  rw [NNReal.coe_mul, NNReal.coe_natCast, ← mul_assoc] at h
  refine le_trans (measureReal_mono ?_) h
  rintro ω ⟨hm, hω⟩
  simpa only [Set.mem_ofPred_eq, prefixNoise_eq_sub, min_eq_left hm] using hω

/-- Lower tail for the first `m` rewards, on trajectories which reach `m` plays. -/
theorem measureReal_prefixSum_sub_le_neg_le (m n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (banditLaw ν π).real {ω | m ≤ pullCount a n ω ∧
      prefixSum a m n ω - m * mean ν a ≤ -ε} ≤ Real.exp (-ε ^ 2 / (2 * c * m)) := by
  have h := (hasSubgaussianMGF_prefixNoise ν π a ha m n).neg.measure_ge_le hε
  rw [NNReal.coe_mul, NNReal.coe_natCast, ← mul_assoc] at h
  refine le_trans (measureReal_mono ?_) h
  rintro ω ⟨hm, hω⟩
  simpa only [Set.mem_ofPred_eq, Pi.neg_apply, neg_neg, prefixNoise_eq_sub, min_eq_left hm]
    using neg_le_neg hω

/-- Probability that the first `m` rewards of the arm `a` add up to at least those of an arm `b`
of no smaller mean, on trajectories which reach `m` plays of both arms. -/
theorem measureReal_prefixSum_le_prefixSum_le (b : ι)
    (hb : HasSubgaussianMGF (fun x ↦ x - mean ν b) c (ν b : Measure ℝ))
    (hab : mean ν a ≤ mean ν b) (m n : ℕ) :
    (banditLaw ν π).real {ω | m ≤ pullCount a n ω ∧ m ≤ pullCount b n ω ∧
      prefixSum b m n ω ≤ prefixSum a m n ω} ≤
        Real.exp (-(m * (mean ν b - mean ν a) ^ 2) / (4 * c)) := by
  have h := (hasSubgaussianMGF_prefixNoise_sub ν π a ha b hb m n).measure_ge_le
    (mul_nonneg m.cast_nonneg (sub_nonneg.2 hab))
  have hexp : -((m : ℝ) * (mean ν b - mean ν a)) ^ 2 / (2 * ((c * (2 * m) : ℝ≥0) : ℝ)) =
      -(m * (mean ν b - mean ν a) ^ 2) / (4 * c) := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · rw [← mul_div_mul_left (-(m * (mean ν b - mean ν a) ^ 2)) (4 * (c : ℝ))
        (Nat.cast_ne_zero.2 hm)]
      push_cast
      ring_nf
  rw [hexp] at h
  refine le_trans (measureReal_mono ?_) h
  rintro ω ⟨hma, hmb, hω⟩
  rw [Set.mem_ofPred_eq, prefixNoise_eq_sub, prefixNoise_eq_sub, min_eq_left hma, min_eq_left hmb]
  linarith

end Concentration

section Uniform

variable (ν : ι → ProbabilityMeasure ℝ)

/-- At any later horizon the noise capped at the current pull count records the
current empirical error multiplied by the number of plays. -/
theorem prefixNoise_pullCount_of_le (a : ι) {t n : ℕ} (ht : t ≤ n) (ω : ℕ → ι × ℝ) :
    prefixNoise ν a (pullCount a t ω) n ω =
      pullCount a t ω * (empMean a t ω - mean ν a) := by
  have h : pullCount a t ω ≤ pullCount a n ω := by
    simp only [pullCount_eq_phaseCount]
    rw [← phaseCount_add_phaseCount (Nat.zero_le t) ht]
    exact Nat.le_add_right _ _
  rw [prefixNoise_eq_sub, min_eq_left h, ← prefixSum_eq_of_le_pullCount ht le_rfl,
    prefixSum_eq_empMean_mul_pullCount le_rfl, mul_sub, mul_comm (empMean _ _ _)]

variable [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    (π : Policy ι) {c : ℝ≥0} (a : ι)

-- Apply the same union bound to either sign of the noise. For any witness time t,
-- its pull count m selects one of the n fixed prefixes at the final horizon.
private lemma measureReal_exists_prefixNoise_gt_le (L : ℝ) (n : ℕ) (f : ℝ → ℝ)
    (hf : ∀ m ∈ Ioc 0 n, HasSubgaussianMGF (fun ω ↦ f (prefixNoise ν a m n ω))
      (c * m) (banditLaw ν π)) :
    (banditLaw ν π).real {ω | ∃ t ≤ n, pullCount a t ω ≠ 0 ∧
      pullCount a t ω * √(2 * c * L / pullCount a t ω) <
        f (pullCount a t ω * (empMean a t ω - mean ν a))} ≤ n * Real.exp (-L) := by
  let E (m : ↥(Ioc 0 n)) := {ω | √(2 * (c * (m.val : ℝ)) * L) < f (prefixNoise ν a m n ω)}
  have hE (m : ↥(Ioc 0 n)) : (banditLaw ν π).real (E m) ≤ Real.exp (-L) := by
    simpa only [E, NNReal.coe_zero, zero_mul, add_zero, NNReal.coe_mul, NNReal.coe_natCast]
      using (hf m m.property).hasSubgammaMGF.measureReal_gt_sqrt_add_le L
  have h := (banditLaw ν π).measureReal_iUnion_fintype_le_card_mul hE
  simp only [Fintype.card_coe, Nat.card_Ioc, Nat.sub_zero] at h
  refine le_trans (measureReal_mono ?_) h
  rintro ω ⟨t, ht, hm, hω⟩
  have hmt : pullCount a t ω ≤ t := by
    rw [pullCount_eq_phaseCount]
    simpa using phaseCount_le_sub a 0 t ω
  refine Set.mem_iUnion.mpr ⟨⟨pullCount a t ω, mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hm,
    hmt.trans ht⟩⟩, ?_⟩
  simp only [E, Set.mem_ofPred_eq, prefixNoise_pullCount_of_le ν a ht]
  rw [← mul_assoc, mul_right_comm, Real.sqrt_mul_eq_mul_sqrt_div _ (Nat.cast_nonneg _)]
  exact hω

variable (ha : HasSubgaussianMGF (fun x ↦ x - mean ν a) c (ν a : Measure ℝ))

include ha

/-- Probability that the upper confidence bound of a played arm ever falls strictly
below its mean by time `n`. The strict inequality allows a zero variance proxy. -/
theorem measureReal_exists_empMean_add_sqrt_lt_le (L : ℝ) (n : ℕ) :
    (banditLaw ν π).real {ω | ∃ t ≤ n, pullCount a t ω ≠ 0 ∧
      empMean a t ω + √(2 * c * L / pullCount a t ω) < mean ν a} ≤ n * Real.exp (-L) := by
  refine le_trans (measureReal_mono ?_)
    (measureReal_exists_prefixNoise_gt_le ν π a (c := c) L n (fun x ↦ -x)
      (fun m _ ↦ (hasSubgaussianMGF_prefixNoise ν π a ha m n).neg))
  rintro ω ⟨t, ht, hm, hω⟩
  refine ⟨t, ht, hm, ?_⟩
  rw [← mul_neg]
  exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

/-- Probability that the lower confidence bound of a played arm ever exceeds its
mean by time `n`, for any real confidence parameter `L`. -/
theorem measureReal_exists_lt_empMean_sub_sqrt_le (L : ℝ) (n : ℕ) :
    (banditLaw ν π).real {ω | ∃ t ≤ n, pullCount a t ω ≠ 0 ∧
      mean ν a < empMean a t ω - √(2 * c * L / pullCount a t ω)} ≤ n * Real.exp (-L) := by
  refine le_trans (measureReal_mono ?_)
    (measureReal_exists_prefixNoise_gt_le ν π a (c := c) L n (fun x ↦ x)
      (fun m _ ↦ hasSubgaussianMGF_prefixNoise ν π a ha m n))
  rintro ω ⟨t, ht, hm, hω⟩
  exact ⟨t, ht, hm, mul_lt_mul_of_pos_left (by linarith) (by positivity)⟩

end Uniform

end TauCeti.Bandit
