/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Bandit.HalvingSchedule
public import TauCeti.Probability.Bandit.Policy
public import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Data.Finset.CastCard
import TauCeti.Data.Fin.Crossing
import TauCeti.MeasureTheory.Integral.Bochner.ExceptionalSet
import TauCeti.MeasureTheory.Integral.Bochner.Finset
import TauCeti.MeasureTheory.Integral.Bochner.Fintype
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Dirac
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Concentration.SubsetSelection

/-!
# Stochastic bandits, their statistics and the regret decomposition

A stochastic bandit on the arms `ι` is a family `ν : ι → ProbabilityMeasure ℝ` of reward laws.
Its interaction with a policy `π` is the law `TauCeti.Bandit.envLaw` of the environment that draws
the reward of every round from `ν` at the arm played. On a trajectory `ω : ℕ → ι × ℝ`, round `t`
plays the arm `(ω t).1` and receives the reward `(ω t).2`.

## Main definitions

* `TauCeti.Bandit.rewardKernel ν`: the Markov kernel `a ↦ ν a`, for countable `ι` with measurable
  singletons.
* `TauCeti.Bandit.banditLaw ν π`: the law of the interaction of `π` with `ν`.
* `TauCeti.Bandit.mean ν a`, `TauCeti.Bandit.gap ν a`: the mean reward of the arm `a`, and, for
  finite nonempty `ι`, the largest mean minus the mean of `a`.
* `TauCeti.Bandit.pullCount a t ω`, `TauCeti.Bandit.empMean a t ω`: the number of plays of the arm
  `a` in the rounds `s < t`, and the mean of its rewards in these rounds (`0` if there is none).
* `TauCeti.Bandit.regret ν π n`: `n` times the largest mean minus the expected sum of the rewards
  of the first `n` rounds.

## Main statements

* `TauCeti.Bandit.gap_eq_zero_iff`, `TauCeti.Bandit.exists_gap_eq_zero`: the optimal arms.
* `TauCeti.Bandit.sum_pullCount`, `TauCeti.Bandit.empMean_mul_pullCount`: the pull counts before
  round `t` add up to `t`, and the empirical mean times the pull count is the sum of the rewards.
* `TauCeti.Bandit.dependsOn_pullCount`, `TauCeti.Bandit.dependsOn_empMean`: the statistics before
  round `t` are functions of the rounds before `t`.
* `TauCeti.Bandit.regret_eq_sum_gap_mul_integral_pullCount`: if every arm has a finite mean, the
  regret after `n` rounds is `∑ a, gap ν a * E[pullCount a n]`.
* `TauCeti.Bandit.regret_nonneg`, `TauCeti.Bandit.regret_le_mul_sup_gap`,
  `TauCeti.Bandit.regret_le_regret_succ`, `TauCeti.Bandit.regret_eq_zero_iff`: under the same
  hypothesis, `0 ≤ regret ν π n ≤ n * max_a gap ν a`, the regret does not decrease in `n`, and it is
  `0` exactly when almost surely every round `t < n` plays an arm of gap `0`.
* `TauCeti.Bandit.gap_eq_zero_of_subsingleton`, `TauCeti.Bandit.regret_eq_zero_of_subsingleton`:
  with a single arm, its gap is `0` and, if its mean is finite, every policy has regret `0`.
* `TauCeti.Bandit.regret_const`: under the same hypothesis, the constant policy at `a` has regret
  `n * gap ν a`.
* `TauCeti.Bandit.mul_measureReal_pullCount_le_le_regret`,
  `TauCeti.Bandit.gap_mul_measureReal_le_pullCount_le_regret`: the regret is at least proportional
  to the probability that an arm whose competitors all have gap at least `d` is played few times,
  and to the probability that an arm of positive gap is played many times. These are the two
  estimates by which lower bounds on the probabilities of events of the history become lower
  bounds on the regret.
* `MeasureTheory.Measure.exists_ne_mul_integral_pullCount_le`: among `K ≥ 2` arms, some arm other
  than a given one has an expected pull count of at most `t / (K - 1)` before round `t`.

The conditional law of the reward of a round given the earlier rounds and its arm is
`TauCeti.Bandit.condDistrib_reward_zero` for round `0` and `TauCeti.Bandit.condDistrib_reward_succ`
for the later rounds, both for the reward kernel, and the expectations of the
reward of one round are `TauCeti.Bandit.integral_ite_arm` and `TauCeti.Bandit.integral_arm_reward`.
When the policy plays a fixed arm `a` in round `0`, the arm and reward of round `0` have the law of
`(a, x)` with `x` drawn from `ν a` (`TauCeti.Bandit.banditLaw_map_eval_zero_of_first_eq_dirac`).

## References

* T. Lattimore and C. Szepesvári, *Bandit Algorithms* (2020), Section 4.5 for gaps and pull
  counts, Lemma 4.5 and Lemma 4.4 for the regret decomposition, and the proof of Theorem 15.2 for
  the lower bounds on the regret by the probabilities of few or many plays of an arm.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory

namespace TauCeti.Bandit

section Bandit

variable {ι : Type*}

/-- The reward kernel `a ↦ ν a` of the stochastic bandit `ν`: the reward of arm `a` is drawn
from `ν a`. -/
def rewardKernel [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    (ν : ι → ProbabilityMeasure ℝ) : Kernel ι ℝ :=
  Kernel.ofFunOfCountable fun a ↦ ν a

/-- The reward kernel of `ν` at the arm `a` is `ν a`. -/
@[simp]
theorem rewardKernel_apply [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    (ν : ι → ProbabilityMeasure ℝ) (a : ι) : rewardKernel ν a = ν a :=
  (rfl)

/-- The reward kernel of a stochastic bandit is a Markov kernel. -/
instance isMarkovKernel_rewardKernel [MeasurableSpace ι] [Countable ι]
    [MeasurableSingletonClass ι] (ν : ι → ProbabilityMeasure ℝ) :
    IsMarkovKernel (rewardKernel ν) :=
  ⟨fun a ↦ by rw [rewardKernel_apply]; infer_instance⟩

/-- The law on trajectories of the interaction of the policy `π` with the stochastic bandit `ν`:
the environment draws the reward of every round from `ν` at the arm played. -/
def banditLaw [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    (ν : ι → ProbabilityMeasure ℝ) (π : Policy ι) : Measure (ℕ → ι × ℝ) :=
  envLaw (fun _ ↦ rewardKernel ν) π

/-- The law of a stochastic bandit is the law of the interaction with its reward kernel. -/
theorem banditLaw_def [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    (ν : ι → ProbabilityMeasure ℝ) (π : Policy ι) :
    banditLaw ν π = envLaw (fun _ ↦ rewardKernel ν) π :=
  (rfl)

/-- The law of a stochastic bandit is a probability measure. -/
instance [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    (ν : ι → ProbabilityMeasure ℝ) (π : Policy ι) : IsProbabilityMeasure (banditLaw ν π) := by
  rw [banditLaw_def]
  infer_instance

/-- If the policy plays `a` in round `0`, the arm and reward of round `0` have the law of the pair
`(a, x)` with `x` drawn from `ν a`. -/
theorem banditLaw_map_eval_zero_of_first_eq_dirac [MeasurableSpace ι] [Countable ι]
    [MeasurableSingletonClass ι] {ν : ι → ProbabilityMeasure ℝ} {π : Policy ι} {a : ι}
    (hπ : π.first = Measure.dirac a) :
    (banditLaw ν π).map (fun ω ↦ ω 0) = (ν a : Measure ℝ).map (Prod.mk a) := by
  rw [banditLaw_def, envLaw_map_eval_zero, hπ, Measure.dirac_compProd, rewardKernel_apply]

/-- If the policy plays `a` in round `0`, a property of the rewards that holds almost surely for
`ν a` holds almost surely for the reward of round `0`, which is played at `a`. -/
theorem ae_banditLaw_eval_zero_of_first_eq_dirac [MeasurableSpace ι] [Countable ι]
    [MeasurableSingletonClass ι] {ν : ι → ProbabilityMeasure ℝ} {π : Policy ι} {a : ι}
    (hπ : π.first = Measure.dirac a) {p : ℝ → Prop} (hp : ∀ᵐ x ∂(ν a : Measure ℝ), p x) :
    ∀ᵐ ω ∂banditLaw ν π, (ω 0).1 = a ∧ p (ω 0).2 := by
  have h : ∀ᵐ q ∂(banditLaw ν π).map (fun ω ↦ ω 0), q.1 = a ∧ p q.2 := by
    rw [banditLaw_map_eval_zero_of_first_eq_dirac hπ,
      (measurableEmbedding_prodMk_left a).ae_map_iff]
    simpa using hp
  exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable h

/-- The mean reward `∫ x ∂(ν a)` of the arm `a`. It is `0` when `ν a` has no finite mean. -/
def mean (ν : ι → ProbabilityMeasure ℝ) (a : ι) : ℝ :=
  ∫ x, x ∂(ν a : Measure ℝ)

/-- Unfolding `TauCeti.Bandit.mean`. -/
theorem mean_def (ν : ι → ProbabilityMeasure ℝ) (a : ι) : mean ν a = ∫ x, x ∂(ν a : Measure ℝ) :=
  (rfl)

/-- The mean reward of an arm whose reward law is the point mass at `y a` is `y a`. -/
@[simp]
theorem mean_diracProba (y : ι → ℝ) (a : ι) : mean (fun b ↦ diracProba (y b)) a = y a := by
  rw [mean_def, diracProba_toMeasure, integral_dirac]

section Gap

variable [Fintype ι] [Nonempty ι] (ν : ι → ProbabilityMeasure ℝ) (a : ι)

/-- The suboptimality gap of the arm `a`: the largest mean reward minus the mean reward of `a`. -/
def gap : ℝ :=
  univ.sup' univ_nonempty (mean ν) - mean ν a

/-- Unfolding `TauCeti.Bandit.gap`. -/
theorem gap_def : gap ν a = univ.sup' univ_nonempty (mean ν) - mean ν a :=
  (rfl)

/-- Every gap is nonnegative. -/
theorem gap_nonneg : 0 ≤ gap ν a :=
  sub_nonneg.2 (le_sup' _ (mem_univ a))

/-- An arm has gap `0` exactly when its mean reward is the largest. -/
theorem gap_eq_zero_iff : gap ν a = 0 ↔ ∀ b, mean ν b ≤ mean ν a := by
  rw [gap_def, sub_eq_zero]
  exact ⟨fun h b ↦ (le_sup' _ (mem_univ b)).trans_eq h,
    fun h ↦ le_antisymm (sup'_le _ _ fun b _ ↦ h b) (le_sup' _ (mem_univ a))⟩

/-- With a single arm, its gap is `0`, whatever its reward law. -/
@[simp]
theorem gap_eq_zero_of_subsingleton [Subsingleton ι] : gap ν a = 0 :=
  (gap_eq_zero_iff ν a).2 fun b ↦ by rw [Subsingleton.elim b a]

/-- Some arm has gap `0`. -/
theorem exists_gap_eq_zero : ∃ a, gap ν a = 0 := by
  obtain ⟨a, -, ha⟩ := exists_mem_eq_sup' univ_nonempty (mean ν)
  exact ⟨a, by rw [gap_def, ha, sub_self]⟩

end Gap

section Count

variable [DecidableEq ι]

/-- The number of rounds `s < t` of the trajectory `ω` in which the arm `a` is played: the
count `TauCeti.Bandit.phaseCount a 0 t ω` from round `0`. -/
def pullCount (a : ι) (t : ℕ) (ω : ℕ → ι × ℝ) : ℕ :=
  phaseCount a 0 t ω

/-- The pull count is the count of plays from round `0`. -/
theorem pullCount_eq_phaseCount (a : ι) (t : ℕ) : pullCount a t = phaseCount a 0 t :=
  (rfl)

variable {a : ι} {t : ℕ} {ω : ℕ → ι × ℝ}

/-- No arm is played before round `0`. -/
@[simp]
theorem pullCount_zero : pullCount a 0 ω = 0 := by
  rw [pullCount_eq_phaseCount, phaseCount_self]

/-- Round `t` adds one play to the arm that it plays. -/
theorem pullCount_succ :
    pullCount a (t + 1) ω = pullCount a t ω + if (ω t).1 = a then 1 else 0 := by
  rw [pullCount_eq_phaseCount, pullCount_eq_phaseCount, phaseCount_succ (Nat.zero_le t)]

variable (a ω) in
/-- The pull count does not decrease from one round to a later one. -/
theorem pullCount_mono : Monotone fun t ↦ pullCount a t ω :=
  monotone_nat_of_le_succ fun t ↦ by
    rw [pullCount_succ]
    exact Nat.le_add_right _ _

/-- The pull count is the number of rounds `s < t` that play the arm `a`. -/
theorem pullCount_eq_sum : pullCount a t ω = ∑ s ∈ range t, if (ω s).1 = a then 1 else 0 := by
  rw [pullCount_eq_phaseCount, phaseCount_def, card_filter, range_eq_Ico]

/-- An arm is played at most once per round. -/
theorem pullCount_le : pullCount a t ω ≤ t := by
  simpa only [pullCount_eq_phaseCount, Nat.sub_zero] using phaseCount_le_sub a 0 t ω

/-- If the arm `a` has more than `u` plays before round `n`, some round `t < n` plays `a` after
exactly `u` earlier plays of it: the pull count increases by at most one per round. -/
theorem exists_arm_eq_and_pullCount_eq_of_lt_pullCount {u n : ℕ} (h : u < pullCount a n ω) :
    ∃ t < n, (ω t).1 = a ∧ pullCount a t ω = u := by
  obtain ⟨t, ht, htu⟩ := Fin.exists_castSucc_le_and_lt_succ (fun i : Fin (n + 1) ↦ pullCount a i ω)
    (by simp) h
  simp only [Fin.val_castSucc, Fin.val_succ, pullCount_succ] at ht htu
  split_ifs at htu with ha
  · exact ⟨t, t.isLt, ha, by omega⟩
  · omega

/-- With finitely many arms, the pull counts before round `t` add up to `t`. -/
@[simp]
theorem sum_pullCount [Fintype ι] : ∑ a, pullCount a t ω = t := by
  simp_rw [pullCount_eq_phaseCount]
  simpa using sum_phaseCount_of_forall_mem (A := univ) (u := 0) (t := t) (ω := ω)
    fun s _ _ ↦ mem_univ _

/-- The pull count is a measurable function of the trajectory. -/
@[fun_prop]
theorem measurable_pullCount [MeasurableSpace ι] [MeasurableSingletonClass ι] (a : ι) (t : ℕ) :
    Measurable (pullCount a t) := by
  rw [pullCount_eq_phaseCount]
  exact measurable_phaseCount a 0 t

/-- The pull count before round `t` depends only on the rounds before `t`. -/
theorem dependsOn_pullCount (a : ι) (t : ℕ) : DependsOn (pullCount a t) (Set.Iio t) := by
  rw [pullCount_eq_phaseCount]
  exact (dependsOn_phaseCount a 0 t).mono Set.Ico_subset_Iio_self

/-- The empirical mean of the rewards of the arm `a` in the rounds `s < t` of the trajectory `ω`:
the sum `TauCeti.Bandit.phaseSum a 0 t ω` of these rewards divided by the pull count. It is `0`
when the arm is not played before round `t`. -/
def empMean (a : ι) (t : ℕ) (ω : ℕ → ι × ℝ) : ℝ :=
  phaseSum a 0 t ω / pullCount a t ω

/-- Unfolding `TauCeti.Bandit.empMean`. -/
theorem empMean_def (a : ι) (t : ℕ) :
    empMean a t = fun ω ↦ phaseSum a 0 t ω / pullCount a t ω :=
  (rfl)

/-- The empirical mean before round `0` is `0`. -/
@[simp]
theorem empMean_zero : empMean a 0 ω = 0 := by
  simp only [empMean_def, pullCount_zero, Nat.cast_zero, div_zero]

/-- The empirical mean times the pull count is the sum of the rewards of the arm, also when the
arm is not played. -/
theorem empMean_mul_pullCount : empMean a t ω * pullCount a t ω = phaseSum a 0 t ω := by
  rcases eq_or_ne (pullCount a t ω) 0 with h | h
  · rw [h, Nat.cast_zero, mul_zero]
    rw [pullCount_eq_phaseCount, phaseCount_def, card_eq_zero, filter_eq_empty_iff] at h
    rw [phaseSum_def]
    exact (sum_eq_zero fun s hs ↦ ite_eq_right (h hs)).symm
  · rw [empMean_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 h)]

/-- The empirical mean is a measurable function of the trajectory. -/
@[fun_prop]
theorem measurable_empMean [MeasurableSpace ι] [MeasurableSingletonClass ι] (a : ι) (t : ℕ) :
    Measurable (empMean a t) := by
  rw [empMean_def]
  fun_prop

/-- The empirical mean before round `t` depends only on the rounds before `t`. -/
theorem dependsOn_empMean (a : ι) (t : ℕ) : DependsOn (empMean a t) (Set.Iio t) := by
  intro ω ω' h
  simp only [empMean_def]
  rw [(dependsOn_phaseSum a 0 t).mono Set.Ico_subset_Iio_self h, dependsOn_pullCount a t h]

/-- Under a finite measure `μ` on trajectories, the integral of the pull count of the arm `a`
before round `n` is the sum over the rounds `t < n` of the `μ`-measure of the event that round `t`
plays `a`. For a probability measure, this is the expected pull count as a sum of probabilities. -/
theorem _root_.MeasureTheory.Measure.integral_pullCount [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (μ : Measure (ℕ → ι × ℝ)) [IsFiniteMeasure μ] (a : ι) (n : ℕ) :
    ∫ ω, (pullCount a n ω : ℝ) ∂μ = ∑ t ∈ range n, μ.real ((fun ω ↦ (ω t).1) ⁻¹' {a}) := by
  have hS (t : ℕ) (ht : t ∈ Ico 0 n) :
      {ω : ℕ → ι × ℝ | t ∈ {s ∈ Ico 0 n | (ω s).1 = a}} = (fun ω ↦ (ω t).1) ⁻¹' {a} := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_filter, ht, true_and, Set.mem_preimage,
      Set.mem_singleton_iff]
  calc ∫ ω, (pullCount a n ω : ℝ) ∂μ
      = ∫ ω, (#{t ∈ Ico 0 n | t ∈ {s ∈ Ico 0 n | (ω s).1 = a}} : ℝ) ∂μ := by
        simp only [filter_mem_eq_inter, inter_eq_right.2 (filter_subset _ _),
          pullCount_eq_phaseCount, phaseCount_def]
    _ = ∑ t ∈ Ico 0 n, μ.real {ω | t ∈ {s ∈ Ico 0 n | (ω s).1 = a}} :=
        integral_card_filter_mem _ _ fun t ht ↦ by
          rw [hS t ht]
          exact (measurableSet_singleton a).preimage (by fun_prop)
    _ = ∑ t ∈ range n, μ.real ((fun ω ↦ (ω t).1) ⁻¹' {a}) := by
        rw [range_eq_Ico]
        exact sum_congr rfl fun t ht ↦ by rw [hS t ht]

/-- Under a probability measure `μ` on trajectories with finitely many arms, the expected pull
counts of all arms before round `n` add up to `n`. -/
@[simp]
theorem _root_.MeasureTheory.Measure.sum_integral_pullCount [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (μ : Measure (ℕ → ι × ℝ)) [IsProbabilityMeasure μ] (n : ℕ) :
    ∑ a, ∫ ω, (pullCount a n ω : ℝ) ∂μ = n := by
  simp_rw [Measure.integral_pullCount]
  rw [sum_comm]
  calc ∑ t ∈ range n, ∑ a, μ.real ((fun ω ↦ (ω t).1) ⁻¹' {a})
      = ∑ _t ∈ range n, (1 : ℝ) :=
        sum_congr rfl fun t _ ↦ sum_measureReal_preimage_singleton_eq_one fun a ↦
          (measurableSet_singleton a).preimage (measurable_fst.comp (measurable_pi_apply t))
    _ = n := by simp

/-- If, almost surely outside a set `E` of trajectories, the arm `a` has at most `u` plays before
round `n`, then its expected pull count before round `n` is at most `u + n * P(E)`. The set `E`
need not be measurable. -/
theorem integral_pullCount_le_add_mul_measureReal [MeasurableSpace ι]
    {μ : Measure (ℕ → ι × ℝ)} [IsProbabilityMeasure μ] {n u : ℕ} {E : Set (ℕ → ι × ℝ)}
    (h : ∀ᵐ ω ∂μ, ω ∉ E → pullCount a n ω ≤ u) :
    ∫ ω, (pullCount a n ω : ℝ) ∂μ ≤ u + n * μ.real E :=
  integral_le_add_mul_measureReal (.of_forall fun _ ↦ Nat.cast_nonneg _)
    (.of_forall fun _ ↦ le_add_of_nonneg_of_le (Nat.cast_nonneg _) (Nat.cast_le.2 pullCount_le))
    (by filter_upwards [h] with ω hω hωE using Nat.cast_le.2 (hω hωE))

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Under a finite measure on trajectories, the pull count of an arm is integrable. -/
theorem integrable_pullCount {μ : Measure (ℕ → ι × ℝ)} [IsFiniteMeasure μ] (a : ι) (t : ℕ) :
    Integrable (fun ω ↦ (pullCount a t ω : ℝ)) μ := by
  refine Integrable.of_bound (by fun_prop) t (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_natCast, Nat.cast_le]
  exact pullCount_le

/-- With finitely many arms, at least two of them, under a probability measure on trajectories,
some arm `b ≠ a` has an expected pull count before round `t` of at most `t / (K - 1)`, where `K`
is the number of arms. -/
theorem _root_.MeasureTheory.Measure.exists_ne_mul_integral_pullCount_le [Fintype ι]
    [Nontrivial ι] (μ : Measure (ℕ → ι × ℝ)) [IsProbabilityMeasure μ] (a : ι) (t : ℕ) :
    ∃ b ≠ a, ((Fintype.card ι : ℝ) - 1) * ∫ ω, (pullCount b t ω : ℝ) ∂μ ≤ t := by
  obtain ⟨b, hb, hmin⟩ := (univ.erase a).exists_min_image
    (fun b ↦ ∫ ω, (pullCount b t ω : ℝ) ∂μ) univ_nontrivial.erase_nonempty
  refine ⟨b, ne_of_mem_erase hb, ?_⟩
  have hcard : ((Fintype.card ι : ℝ) - 1) = #(univ.erase a) := by
    rw [cast_card_erase_of_mem (mem_univ a), card_univ]
  rw [hcard, ← nsmul_eq_mul, ← μ.sum_integral_pullCount t]
  exact (card_nsmul_le_sum _ _ _ hmin).trans
    (sum_le_univ_sum_of_nonneg fun b ↦ integral_nonneg fun ω ↦ Nat.cast_nonneg _)

end Count

/-! ### Regret -/

section Regret

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι] [Nonempty ι]
  {ν : ι → ProbabilityMeasure ℝ} (π : Policy ι)

variable (ν) in
/-- The regret of the policy `π` on the stochastic bandit `ν` after `n` rounds: `n` times the
largest mean reward minus the expected sum of the rewards of the rounds `t < n`. -/
def regret (n : ℕ) : ℝ :=
  n * univ.sup' univ_nonempty (mean ν) - ∫ ω, ∑ t ∈ range n, (ω t).2 ∂banditLaw ν π

/-- Unfolding `TauCeti.Bandit.regret`. -/
theorem regret_def (n : ℕ) : regret ν π n =
    n * univ.sup' univ_nonempty (mean ν) - ∫ ω, ∑ t ∈ range n, (ω t).2 ∂banditLaw ν π :=
  (rfl)

/-- The regret after `0` rounds is `0`. -/
@[simp]
theorem regret_zero : regret ν π 0 = 0 := by
  simp only [regret_def, Nat.cast_zero, zero_mul, sum_range_zero, integral_zero, sub_zero]

/-- The expected gap of the arm of round `t` is the sum of the gaps weighted by the probabilities
of the arms. -/
theorem integral_gap_arm (t : ℕ) :
    ∫ ω, gap ν (ω t).1 ∂banditLaw ν π =
      ∑ a, (banditLaw ν π).real ((fun ω ↦ (ω t).1) ⁻¹' {a}) * gap ν a := by
  simpa only [smul_eq_mul] using integral_comp_eq_sum_measureReal_preimage_singleton
    (μ := banditLaw ν π) (Y := fun ω ↦ (ω t).1)
    (measurable_fst.comp (measurable_pi_apply t)).aemeasurable (gap ν)

/-- If every arm has a finite mean, the expected gap of the arm of round `t` is the largest mean
reward minus the expected reward of round `t`. -/
theorem integral_gap_arm_eq_sub (hν : ∀ a, Integrable (fun x ↦ x) (ν a : Measure ℝ)) (t : ℕ) :
    ∫ ω, gap ν (ω t).1 ∂banditLaw ν π =
      univ.sup' univ_nonempty (mean ν) - ∫ ω, (ω t).2 ∂banditLaw ν π := by
  have hX := integral_arm_reward (fun _ ↦ rewardKernel ν) π (t := t) (F := fun _ x ↦ x)
    fun a ↦ by simpa only [rewardKernel_apply] using hν a
  have hP := sum_measureReal_preimage_singleton_eq_one (μ := banditLaw ν π)
    (X := fun ω ↦ (ω t).1) fun a ↦ measurableSet_singleton a |>.preimage (by fun_prop)
  rw [integral_gap_arm, banditLaw_def, hX]
  simp_rw [gap_def, mul_sub, sum_sub_distrib, ← sum_mul, ← banditLaw_def, hP, one_mul,
    rewardKernel_apply, smul_eq_mul, mean_def]

omit [Fintype ι] [Nonempty ι] in
/-- If every arm has a finite mean, the reward of every round is integrable. -/
theorem integrable_reward [Finite ι] (hν : ∀ a, Integrable (fun x ↦ x) (ν a : Measure ℝ))
    (t : ℕ) : Integrable (fun ω ↦ (ω t).2) (banditLaw ν π) := by
  rw [banditLaw_def]
  exact integrable_arm_reward _ π (t := t) (F := fun _ x ↦ x)
    fun a ↦ by simpa only [rewardKernel_apply] using hν a

/-- If every arm has a finite mean, the regret after `n` rounds is the sum over the rounds `t < n`
of the expected gap of the arm of round `t`. -/
theorem regret_eq_sum_integral_gap (hν : ∀ a, Integrable (fun x ↦ x) (ν a : Measure ℝ))
    (n : ℕ) : regret ν π n = ∑ t ∈ range n, ∫ ω, gap ν (ω t).1 ∂banditLaw ν π := by
  rw [regret_def, integral_finsetSum _ fun t _ ↦ integrable_reward π hν t]
  simp_rw [integral_gap_arm_eq_sub π hν]
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]

/-- **Regret decomposition.** If every arm has a finite mean, the regret after `n` rounds is the
sum over the arms of the gap times the expected pull count before round `n`. -/
theorem regret_eq_sum_gap_mul_integral_pullCount [DecidableEq ι]
    (hν : ∀ a, Integrable (fun x ↦ x) (ν a : Measure ℝ)) (n : ℕ) :
    regret ν π n = ∑ a, gap ν a * ∫ ω, (pullCount a n ω : ℝ) ∂banditLaw ν π := by
  simp_rw [regret_eq_sum_integral_gap π hν, integral_gap_arm, Measure.integral_pullCount, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun t _ ↦ sum_congr rfl fun a _ ↦ mul_comm _ _

/-- If every arm has a finite mean, the regret is nonnegative. -/
theorem regret_nonneg (hν : ∀ a, Integrable (fun x ↦ x) (ν a : Measure ℝ)) (n : ℕ) :
    0 ≤ regret ν π n := by
  rw [regret_eq_sum_integral_gap π hν]
  exact sum_nonneg fun t _ ↦ integral_nonneg fun ω ↦ gap_nonneg ν _

/-- The gap of the arm of round `t` is integrable. -/
theorem integrable_gap_arm (t : ℕ) :
    Integrable (fun ω ↦ gap ν (ω t).1) (banditLaw ν π) := by
  have h := Integrable.comp_measurable (μ := banditLaw ν π)
    (f := fun ω : ℕ → ι × ℝ ↦ (ω t).1) (g := gap ν) Integrable.of_finite
    (measurable_fst.comp (measurable_pi_apply t))
  simpa only [Function.comp_def] using h

/-- If every arm has a finite mean, the regret after `n` rounds is at most `n` times the largest
gap. -/
theorem regret_le_mul_sup_gap (hν : ∀ a, Integrable (fun x ↦ x) (ν a : Measure ℝ)) (n : ℕ) :
    regret ν π n ≤ n * univ.sup' univ_nonempty (gap ν) := by
  rw [regret_eq_sum_integral_gap π hν]
  calc ∑ t ∈ range n, ∫ ω, gap ν (ω t).1 ∂banditLaw ν π
      ≤ ∑ t ∈ range n, ∫ _, univ.sup' univ_nonempty (gap ν) ∂banditLaw ν π :=
        sum_le_sum fun t _ ↦ integral_mono (integrable_gap_arm π t) (integrable_const _)
          fun ω ↦ le_sup' (gap ν) (mem_univ _)
    _ = n * univ.sup' univ_nonempty (gap ν) := by simp

/-- If every arm has a finite mean, the regret does not decrease from one round to the next. -/
theorem regret_le_regret_succ (hν : ∀ a, Integrable (fun x ↦ x) (ν a : Measure ℝ)) (n : ℕ) :
    regret ν π n ≤ regret ν π (n + 1) := by
  rw [regret_eq_sum_integral_gap π hν, regret_eq_sum_integral_gap π hν, sum_range_succ]
  exact le_add_of_nonneg_right (integral_nonneg fun ω ↦ gap_nonneg ν _)

/-- If every arm has a finite mean, the regret after `n` rounds is `0` exactly when, almost
surely, every round `t < n` plays an arm of gap `0`. -/
theorem regret_eq_zero_iff (hν : ∀ a, Integrable (fun x ↦ x) (ν a : Measure ℝ)) (n : ℕ) :
    regret ν π n = 0 ↔ ∀ t < n, ∀ᵐ ω ∂banditLaw ν π, gap ν (ω t).1 = 0 := by
  rw [regret_eq_sum_integral_gap π hν,
    sum_eq_zero_iff_of_nonneg fun t _ ↦ integral_nonneg fun ω ↦ gap_nonneg ν _]
  refine forall_congr' fun t ↦ ?_
  rw [mem_range, integral_eq_zero_iff_of_nonneg (fun ω ↦ gap_nonneg ν _) (integrable_gap_arm π t)]
  simp only [Filter.EventuallyEq, Pi.zero_apply]

/-- With a single arm of finite mean, the regret of every policy is `0`. -/
theorem regret_eq_zero_of_subsingleton [Subsingleton ι]
    (hν : ∀ a, Integrable (fun x ↦ x) (ν a : Measure ℝ)) (n : ℕ) : regret ν π n = 0 :=
  (regret_eq_zero_iff π hν n).2 fun _ _ ↦ ae_of_all _ fun _ ↦ gap_eq_zero_of_subsingleton ν _

/-- If every arm has a finite mean, the regret of the constant policy at `a` after `n` rounds is
`n` times the gap of `a`. -/
theorem regret_const (hν : ∀ a, Integrable (fun x ↦ x) (ν a : Measure ℝ)) (a : ι) (n : ℕ) :
    regret ν (Policy.const a) n = n * gap ν a := by
  have h (t : ℕ) : ∫ ω, gap ν (ω t).1 ∂banditLaw ν (Policy.const a) = gap ν a := by
    rw [banditLaw_def]
    exact integral_eq_const ((ae_forall_arm_eq_const _ a).mono fun ω hω ↦ by simp only [hω t])
  simp [regret_eq_sum_integral_gap _ hν, h]

/-- If every arm has a finite mean, the gap of the arm `a` times its expected pull count before
round `n` is at most the regret after `n` rounds. -/
theorem gap_mul_integral_pullCount_le_regret [DecidableEq ι]
    (hν : ∀ a, Integrable (fun x ↦ x) (ν a : Measure ℝ)) (a : ι) (n : ℕ) :
    gap ν a * ∫ ω, (pullCount a n ω : ℝ) ∂banditLaw ν π ≤ regret ν π n := by
  rw [regret_eq_sum_gap_mul_integral_pullCount π hν]
  exact single_le_sum (f := fun b ↦ gap ν b * ∫ ω, (pullCount b n ω : ℝ) ∂banditLaw ν π)
    (fun b _ ↦ mul_nonneg (gap_nonneg ν b) (integral_nonneg fun ω ↦ Nat.cast_nonneg _))
    (mem_univ a)

/-- If every arm has a finite mean and every arm other than `a` has gap at least `d`, then `d`
times the expected number of rounds before `n` that do not play `a` is at most the regret after
`n` rounds. -/
theorem mul_sub_integral_pullCount_le_regret [DecidableEq ι]
    (hν : ∀ a, Integrable (fun x ↦ x) (ν a : Measure ℝ)) {a : ι} {d : ℝ}
    (hd : ∀ b ≠ a, d ≤ gap ν b) (n : ℕ) :
    d * (n - ∫ ω, (pullCount a n ω : ℝ) ∂banditLaw ν π) ≤ regret ν π n := by
  have hE (b : ι) : 0 ≤ ∫ ω, (pullCount b n ω : ℝ) ∂banditLaw ν π :=
    integral_nonneg fun ω ↦ Nat.cast_nonneg _
  rw [← (banditLaw ν π).sum_integral_pullCount n, ← sum_erase_eq_sub (mem_univ a), mul_sum,
    regret_eq_sum_gap_mul_integral_pullCount π hν]
  calc ∑ b ∈ univ.erase a, d * ∫ ω, (pullCount b n ω : ℝ) ∂banditLaw ν π
      ≤ ∑ b ∈ univ.erase a, gap ν b * ∫ ω, (pullCount b n ω : ℝ) ∂banditLaw ν π :=
        sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_right (hd b (ne_of_mem_erase hb)) (hE b)
    _ ≤ ∑ b, gap ν b * ∫ ω, (pullCount b n ω : ℝ) ∂banditLaw ν π :=
        sum_le_univ_sum_of_nonneg fun b ↦ mul_nonneg (gap_nonneg ν b) (hE b)

/-- **Regret from few plays of an arm.** If every arm has a finite mean and every arm other than
`a` has gap at least `d ≥ 0`, then for every threshold `s`, the regret after `n` rounds is at
least `d * (n - s)` times the probability that `a` is played at most `s` times before round `n`. -/
theorem mul_measureReal_pullCount_le_le_regret [DecidableEq ι]
    (hν : ∀ a, Integrable (fun x ↦ x) (ν a : Measure ℝ)) {a : ι} {d : ℝ} (hd₀ : 0 ≤ d)
    (hd : ∀ b ≠ a, d ≤ gap ν b) (n : ℕ) (s : ℝ) :
    d * (n - s) * (banditLaw ν π).real {ω | (pullCount a n ω : ℝ) ≤ s} ≤ regret ν π n := by
  refine le_trans ?_ (mul_sub_integral_pullCount_le_regret π hν hd n)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hd₀
  have hint := integrable_pullCount (μ := banditLaw ν π) a n
  have hset : {ω | (pullCount a n ω : ℝ) ≤ s} =
      {ω | (n : ℝ) - s ≤ n - pullCount a n ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, sub_le_sub_iff_left]
  rw [hset]
  calc ((n : ℝ) - s) * (banditLaw ν π).real {ω | (n : ℝ) - s ≤ n - pullCount a n ω}
      ≤ ∫ ω, ((n : ℝ) - pullCount a n ω) ∂banditLaw ν π :=
        mul_meas_ge_le_integral_of_nonneg
          (ae_of_all _ fun ω ↦ sub_nonneg.2 (Nat.cast_le.2 pullCount_le))
          ((integrable_const _).sub hint) _
    _ = n - ∫ ω, (pullCount a n ω : ℝ) ∂banditLaw ν π := by
        rw [integral_const_sub hint, probReal_univ, one_smul]

/-- **Regret from many plays of an arm.** If every arm has a finite mean, then for every
threshold `s`, the regret after `n` rounds is at least the gap of the arm `a` times `s` times the
probability that `a` is played at least `s` times before round `n`. -/
theorem gap_mul_measureReal_le_pullCount_le_regret [DecidableEq ι]
    (hν : ∀ a, Integrable (fun x ↦ x) (ν a : Measure ℝ)) (a : ι) (n : ℕ) (s : ℝ) :
    gap ν a * s * (banditLaw ν π).real {ω | s ≤ (pullCount a n ω : ℝ)} ≤ regret ν π n := by
  refine le_trans ?_ (gap_mul_integral_pullCount_le_regret π hν a n)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω ↦ Nat.cast_nonneg _) (integrable_pullCount a n) s) (gap_nonneg ν a)

end Regret

end Bandit

end TauCeti.Bandit
