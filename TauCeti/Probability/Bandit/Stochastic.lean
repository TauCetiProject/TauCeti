/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Probability.Bandit.HalvingSchedule
public import TauCeti.Probability.Bandit.Policy

/-!
# Stochastic bandits and their statistics

A stochastic bandit is a family of probability laws for the rewards of its arms. Its interaction
with a policy has law `TauCeti.Bandit.banditLaw`. The joint law of a round gives the reward law
restricted to plays of a given arm, and thus the expected contribution of that arm to the round.

We also define the arm means and gaps, the number of plays of an arm before a round, and the
empirical mean of those plays. Counts and empirical means depend only on the preceding history.
They are used in the analysis of adaptive sampling and in the decomposition of expected regret.

See T. Lattimore and C. Szepesvári, *Bandit Algorithms* (2020), §4.5 for gaps and pull counts.
The related Lean Machine Learning formalization (`SequentialLearning.FiniteActions` and
`Online.Bandit.Regret`) uses action and reward processes on an arbitrary probability space.
Here the statistics are functions on trajectories and the sampling law comes from
`TauCeti.Bandit.envLaw`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set

namespace TauCeti.Bandit

variable {ι : Type*}

/-- The mean of the reward law of arm `a`. -/
def mean (ν : ι → ProbabilityMeasure ℝ) (a : ι) : ℝ :=
  ∫ x, x ∂(ν a : Measure ℝ)

theorem mean_def (ν : ι → ProbabilityMeasure ℝ) (a : ι) :
    mean ν a = ∫ x, x ∂(ν a : Measure ℝ) :=
  (rfl)

section Gap

variable [Fintype ι] (ν : ι → ProbabilityMeasure ℝ)

/-- The largest arm mean minus the mean of arm `a`. -/
def gap (a : ι) : ℝ :=
  univ.sup' ⟨a, mem_univ a⟩ (mean ν) - mean ν a

theorem gap_def (a : ι) : gap ν a = univ.sup' ⟨a, mem_univ a⟩ (mean ν) - mean ν a :=
  (rfl)

/-- The suboptimality gap of each arm is nonnegative. -/
theorem gap_nonneg (a : ι) : 0 ≤ gap ν a := by
  rw [gap_def, sub_nonneg]
  exact le_sup' (mean ν) (mem_univ a)

/-- An arm has zero gap exactly when its mean is largest among the arm means. -/
theorem gap_eq_zero_iff {a : ι} : gap ν a = 0 ↔ ∀ b, mean ν b ≤ mean ν a := by
  rw [gap_def, sub_eq_zero]
  constructor
  · intro h b
    rw [← h]
    exact le_sup' (mean ν) (mem_univ b)
  · intro h
    exact le_antisymm (Finset.sup'_le _ _ fun b _ ↦ h b) (le_sup' (mean ν) (mem_univ a))

/-- There is an optimal arm in any nonempty finite bandit. -/
theorem exists_gap_eq_zero [Nonempty ι] : ∃ a, gap ν a = 0 := by
  obtain ⟨a, _, ha⟩ := exists_mem_eq_sup' (H := univ_nonempty) (mean ν)
  exact ⟨a, by simp [gap_def, ha]⟩

end Gap

section Law

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]

/-- The kernel assigning each arm its stationary reward law. -/
def rewardKernel (ν : ι → ProbabilityMeasure ℝ) : Kernel ι ℝ :=
  Kernel.ofFunOfCountable fun a ↦ (ν a : Measure ℝ)

@[simp]
theorem rewardKernel_apply (ν : ι → ProbabilityMeasure ℝ) (a : ι) :
    rewardKernel ν a = (ν a : Measure ℝ) :=
  (rfl)

instance isMarkovKernel_rewardKernel (ν : ι → ProbabilityMeasure ℝ) :
    IsMarkovKernel (rewardKernel ν) := by
  constructor
  intro a
  rw [rewardKernel_apply]
  infer_instance

/-- The trajectory law of the policy `π` interacting with the stochastic bandit `ν`. -/
def banditLaw (ν : ι → ProbabilityMeasure ℝ) (π : Policy ι) : Measure (ℕ → ι × ℝ) :=
  envLaw (fun _ ↦ rewardKernel ν) π

theorem banditLaw_def (ν : ι → ProbabilityMeasure ℝ) (π : Policy ι) :
    banditLaw ν π = envLaw (fun _ ↦ rewardKernel ν) π :=
  (rfl)

instance (ν : ι → ProbabilityMeasure ℝ) (π : Policy ι) : IsProbabilityMeasure (banditLaw ν π) := by
  rw [banditLaw_def]
  infer_instance

variable (ν : ι → ProbabilityMeasure ℝ) (π : Policy ι)

/-- The reward measure of round `t` restricted to plays of arm `a` is the arm's reward law
scaled by the probability of playing `a`. This also holds for an arm played with probability
zero. -/
theorem map_reward_restrict_banditLaw (t : ℕ) (a : ι) :
    ((banditLaw ν π).restrict {ω | (ω t).1 = a}).map (fun ω ↦ (ω t).2) =
      banditLaw ν π {ω | (ω t).1 = a} • (ν a : Measure ℝ) := by
  have harm : Measurable fun ω : ℕ → ι × ℝ ↦ (ω t).1 := by fun_prop
  have hreward : Measurable fun ω : ℕ → ι × ℝ ↦ (ω t).2 := by fun_prop
  have ha := measurableSet_singleton a
  have harm_eq : (banditLaw ν π).map (fun ω ↦ (ω t).1) {a} =
      banditLaw ν π {ω | (ω t).1 = a} :=
    Measure.map_apply harm ha
  have hrect (s : Set ℝ) : {ω : ℕ → ι × ℝ | (ω t).1 = a} ∩ (fun ω ↦ (ω t).2) ⁻¹' s =
      (fun ω ↦ ω t) ⁻¹' ({a} ×ˢ s) := by
    ext ω
    rfl
  ext s hs
  calc
    _ = (banditLaw ν π).map (fun ω ↦ ω t) ({a} ×ˢ s) := by
      rw [Measure.map_apply hreward hs, Measure.restrict_apply (hreward hs), inter_comm, hrect,
        Measure.map_apply (measurable_pi_apply t) (ha.prod hs)]
    _ = _ := by
      rw [smul_apply, ← harm_eq, banditLaw_def, envLaw_map_eval, Measure.compProd_apply_prod ha hs,
        lintegral_singleton, rewardKernel_apply, smul_eq_mul, mul_comm]

/-- An integrable function of the reward of arm `a` gives an integrable contribution from the
plays of that arm in round `t`. -/
theorem integrable_indicator_reward_banditLaw (t : ℕ) (a : ι) {f : ℝ → ℝ}
    (hf : Integrable f (ν a : Measure ℝ)) :
    Integrable ({ω | (ω t).1 = a}.indicator fun ω ↦ f (ω t).2) (banditLaw ν π) := by
  have ha : MeasurableSet {ω : ℕ → ι × ℝ | (ω t).1 = a} :=
    (measurableSet_singleton a).preimage (by fun_prop)
  have hreward : Measurable fun ω : ℕ → ι × ℝ ↦ (ω t).2 := by fun_prop
  rw [integrable_indicator_iff ha]
  have hf' : Integrable f
      (((banditLaw ν π).restrict {ω | (ω t).1 = a}).map (fun ω ↦ (ω t).2)) := by
    rw [map_reward_restrict_banditLaw]
    exact hf.smul_measure (by finiteness)
  exact hf'.comp_aemeasurable hreward.aemeasurable

/-- The expected contribution from arm `a` in round `t` factors into the probability of playing
that arm and the expectation under its reward law. -/
theorem integral_indicator_reward_banditLaw (t : ℕ) (a : ι) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (ν a : Measure ℝ)) :
    ∫ ω, {ω | (ω t).1 = a}.indicator (fun ω ↦ f (ω t).2) ω ∂banditLaw ν π =
      (banditLaw ν π).real {ω | (ω t).1 = a} * ∫ x, f x ∂(ν a : Measure ℝ) := by
  have ha : MeasurableSet {ω : ℕ → ι × ℝ | (ω t).1 = a} :=
    (measurableSet_singleton a).preimage (by fun_prop)
  have hreward : Measurable fun ω : ℕ → ι × ℝ ↦ (ω t).2 := by fun_prop
  rw [integral_indicator ha, ← integral_map hreward.aemeasurable,
    map_reward_restrict_banditLaw, integral_smul_measure]
  · rfl
  · rw [map_reward_restrict_banditLaw]
    exact hf.mono_ac Measure.smul_absolutelyContinuous

end Law

section Statistics

variable [DecidableEq ι]

/-- The number of plays of arm `a` in the rounds strictly before `t`. -/
def pullCount (a : ι) (t : ℕ) (ω : ℕ → ι × ℝ) : ℕ :=
  phaseCount a 0 t ω

@[simp]
theorem phaseCount_zero_left (a : ι) (t : ℕ) (ω : ℕ → ι × ℝ) :
    phaseCount a 0 t ω = pullCount a t ω :=
  (rfl)

theorem pullCount_def (a : ι) (t : ℕ) (ω : ℕ → ι × ℝ) :
    pullCount a t ω = #{s ∈ range t | (ω s).1 = a} := by
  rw [← phaseCount_zero_left, phaseCount_def, Nat.Ico_zero_eq_range]

@[simp]
theorem pullCount_zero (a : ι) (ω : ℕ → ι × ℝ) : pullCount a 0 ω = 0 := by
  rw [← phaseCount_zero_left, phaseCount_self]

/-- A round increases the pull count by one exactly for the arm played in that round. -/
theorem pullCount_succ (a : ι) (t : ℕ) (ω : ℕ → ι × ℝ) :
    pullCount a (t + 1) ω = pullCount a t ω + if (ω t).1 = a then 1 else 0 := by
  simpa only [phaseCount_zero_left] using
    (phaseCount_succ (a := a) (ω := ω) (Nat.zero_le t))

/-- Every round contributes to exactly one arm's pull count. -/
theorem sum_pullCount [Fintype ι] (t : ℕ) (ω : ℕ → ι × ℝ) :
    ∑ a, pullCount a t ω = t := by
  simpa only [phaseCount_zero_left, Nat.sub_zero] using
    (sum_phaseCount_of_forall_mem (A := univ) (u := 0) (t := t) (ω := ω)
      fun _ _ _ ↦ mem_univ _)

/-- The empirical mean of the rewards of arm `a` in the rounds before `t`, with value zero if
the arm has yet to be played. -/
def empMean (a : ι) (t : ℕ) (ω : ℕ → ι × ℝ) : ℝ :=
  phaseSum a 0 t ω / pullCount a t ω

theorem empMean_def (a : ι) (t : ℕ) (ω : ℕ → ι × ℝ) :
    empMean a t ω = phaseSum a 0 t ω / pullCount a t ω :=
  (rfl)

/-- Multiplying the empirical mean by the pull count recovers the total reward of the arm,
including when the count is zero. -/
theorem empMean_mul_pullCount (a : ι) (t : ℕ) (ω : ℕ → ι × ℝ) :
    empMean a t ω * pullCount a t ω = phaseSum a 0 t ω := by
  rw [empMean_def]
  by_cases h : pullCount a t ω = 0
  · have hempty : {s ∈ range t | (ω s).1 = a} = ∅ := by
      rwa [← card_eq_zero, ← pullCount_def]
    simp [h, phaseSum_def, ← sum_filter, hempty]
  · exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr h)

/-- The pull count depends only on the rounds before `t`. -/
theorem dependsOn_pullCount (a : ι) (t : ℕ) : DependsOn (pullCount a t) (Set.Iio t) := by
  have hsub : Set.Ico 0 t ⊆ Set.Iio t := fun _ hs ↦ hs.2
  exact (dependsOn_phaseCount a 0 t).mono hsub

/-- The empirical mean depends only on the rounds before `t`. -/
theorem dependsOn_empMean (a : ι) (t : ℕ) : DependsOn (empMean a t) (Set.Iio t) := by
  intro ω ω' h
  rw [empMean_def, empMean_def, dependsOn_pullCount a t h,
    dependsOn_phaseSum a 0 t (fun s hs ↦ h s hs.2)]

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

@[fun_prop]
theorem measurable_pullCount (a : ι) (t : ℕ) : Measurable (pullCount a t) :=
  (measurable_phaseCount a 0 t)

@[fun_prop]
theorem measurable_empMean (a : ι) (t : ℕ) : Measurable (empMean a t) := by
  simp only [funext (empMean_def a t)]
  fun_prop

end Statistics

end TauCeti.Bandit
