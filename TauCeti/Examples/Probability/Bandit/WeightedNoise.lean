/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Bandit.PrefixSum
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Checks of the concentration bounds for adaptively sampled rewards

This file tests `TauCeti.Bandit.hasSubgaussianMGF_weightedNoise` and the bounds on the first
rewards of an arm from `TauCeti.Probability.Bandit.PrefixSum` on small cases.

* `prefixSum` on the trajectory with arms `0, 1, 0, 0` and rewards `2, 5, 4, 7`: the counted
  rounds are those in which the arm has fewer than `m` earlier plays, the sum stops changing once
  the arm has `m` plays, and with fewer plays it is the whole reward sum of the arm.
* A policy that plays a single arm `a`: the weight `1` at `a` gives the variance proxy `c * n`
  for the sum of the first `n` centred rewards, the proxy of a sum of `n` independent
  `c`-sub-Gaussian variables.
* A weight may not read the reward of its own round. If every reward of the first arm lies at the
  distance `d ≠ 0` from its mean, as for a Rademacher arm with `d = 1`, the weight `±1` given by
  the sign of the deviation of the reward of round `0` turns the noise into the constant `d`,
  which is sub-Gaussian for no variance proxy.
* Arms without sub-Gaussian control must have weight `0`. For an arm without exponential moment
  of order `θ`, such as an arm with the exponential law of rate `1` and `θ = 1`, the weight `1`
  gives a noise whose exponential moment of order `θ` is infinite.
* The confidence bound `measureReal_exists_empMean_add_sqrt_lt_le` needs its strict inequality
  at the variance proxy `0`. For a Dirac arm played in round `0`, the event with `≤` in place of
  `<` has probability one, while the bound `n * exp (-L)` is below one for `L > log n`.

The bounds are those of T. Lattimore and C. Szepesvári, *Bandit Algorithms* (2020),
Lemma 20.2, Corollary 5.5 and inequality (7.7).
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory TauCeti.Bandit
open Real (exp)
open scoped NNReal

namespace TauCeti.Examples.BanditWeightedNoise

/-! ### The first rewards of an arm on a fixed trajectory -/

/-- The trajectory with arms `0, 1, 0, 0` and rewards `2, 5, 4, 7` in the rounds `0` to `3`. Every
later round repeats round `3`. -/
def traj (t : ℕ) : Fin 2 × ℝ :=
  if t = 0 then (0, 2) else if t = 1 then (1, 5) else if t = 2 then (0, 4) else (0, 7)

-- Each check unfolds `prefixSum` and `pullCount` into sums over the first four rounds.

/-- The first two rewards of arm `0` before round `4` are those of rounds `0` and `2`. -/
example : prefixSum 0 2 4 traj = 6 := by
  simp only [prefixSum_def, sum_range_succ, sum_range_zero, pullCount_eq_sum, traj]
  norm_num

/-- The first reward of arm `0` is that of round `0`. -/
example : prefixSum 0 1 4 traj = 2 := by
  simp only [prefixSum_def, sum_range_succ, sum_range_zero, pullCount_eq_sum, traj]
  norm_num

/-- Counting the rounds in which arm `0` has at most `2` earlier plays, instead of fewer than `2`,
would also count round `3`. -/
example :
    ∑ s ∈ range 4, (if (traj s).1 = 0 ∧ pullCount 0 s traj ≤ 2 then (traj s).2 else 0) = 13 := by
  simp only [sum_range_succ, sum_range_zero, pullCount_eq_sum, traj]
  norm_num

/-- Arm `0` has only three plays before round `4`, so its first five rewards are all its rewards,
and they sum to its empirical mean times its pull count. -/
example : prefixSum 0 5 4 traj = 13 ∧ empMean 0 4 traj * pullCount 0 4 traj = 13 := by
  rw [empMean_mul_pullCount]
  simp only [prefixSum_def, phaseSum_def, ← range_eq_Ico, sum_range_succ, sum_range_zero,
    pullCount_eq_sum, traj]
  norm_num

/-- Arm `1` is played once, in round `1`. -/
example : prefixSum 1 2 4 traj = 5 := by
  simp only [prefixSum_def, sum_range_succ, sum_range_zero, pullCount_eq_sum, traj]
  norm_num

/-- Once arm `0` has two plays, at round `3`, its prefix of length `2` no longer changes. -/
example : prefixSum 0 2 3 traj = 6 ∧ prefixSum 0 2 4 traj = 6 := by
  simp only [prefixSum_def, sum_range_succ, sum_range_zero, pullCount_eq_sum, traj]
  norm_num

variable {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
  {ν : ι → ProbabilityMeasure ℝ} {π : Policy ι} {a : ι}

/-- The empty prefix has centred sum `0` and variance proxy `0`, and its tail bound reads
`exp (-ε ^ 2 / 0) = 1`. -/
example [DecidableEq ι] {c : ℝ≥0}
    (ha : HasSubgaussianMGF (fun x ↦ x - mean ν a) c (ν a : Measure ℝ)) (n : ℕ) (ε : ℝ) :
    HasSubgaussianMGF (prefixNoise ν a 0 n) 0 (banditLaw ν π) ∧
      Real.exp (-ε ^ 2 / (2 * c * (0 : ℕ))) = 1 := by
  have h := hasSubgaussianMGF_prefixNoise ν π a ha 0 n
  rw [Nat.cast_zero, mul_zero] at h
  exact ⟨h, by simp⟩

/-! ### The arm and reward of round `0` -/

/-- If the policy plays `a` in round `0`, the arm and reward of round `0` have the law of the pair
`(a, x)` with `x` drawn from `ν a`. -/
theorem banditLaw_map_eval_zero_of_first_eq_dirac (hπ : π.first = Measure.dirac a) :
    (banditLaw ν π).map (fun ω ↦ ω 0) = (ν a : Measure ℝ).map (Prod.mk a) := by
  rw [banditLaw_def, envLaw_map_eval_zero, hπ, Measure.dirac_compProd, rewardKernel_apply]

/-- If the policy plays `a` in round `0`, a property of the rewards that holds almost surely for
`ν a` holds almost surely for the reward of round `0`, which is played at `a`. -/
theorem ae_banditLaw_eval_zero_of_first_eq_dirac (hπ : π.first = Measure.dirac a)
    {p : ℝ → Prop} (hp : ∀ᵐ x ∂(ν a : Measure ℝ), p x) :
    ∀ᵐ ω ∂banditLaw ν π, (ω 0).1 = a ∧ p (ω 0).2 := by
  have h : ∀ᵐ q ∂(banditLaw ν π).map (fun ω ↦ ω 0), q.1 = a ∧ p q.2 := by
    rw [banditLaw_map_eval_zero_of_first_eq_dirac hπ,
      (measurableEmbedding_prodMk_left a).ae_map_iff]
    simpa using hp
  exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable h

/-! ### The strict inequality of the confidence bound at variance proxy `0` -/

section DecidableEq

variable [DecidableEq ι]

/-- With `≤` in place of `<`, the event of `measureReal_exists_empMean_add_sqrt_lt_le` at the
variance proxy `0` has probability one from `n = 1` on, for a Dirac arm `a` played in round `0`:
the empirical mean after round `0` is the mean. -/
theorem measureReal_exists_empMean_add_sqrt_le_eq_one {μ : ℝ}
    (hν : (ν a : Measure ℝ) = Measure.dirac μ) (hπ : π.first = Measure.dirac a) (L : ℝ) {n : ℕ}
    (hn : 1 ≤ n) :
    (banditLaw ν π).real {ω | ∃ t ≤ n, pullCount a t ω ≠ 0 ∧
      empMean a t ω + √(2 * ((0 : ℝ≥0) : ℝ) * L / pullCount a t ω) ≤ mean ν a} = 1 := by
  have hmean : mean ν a = μ := by rw [mean_def, hν, integral_dirac]
  have hae : ∀ᵐ ω ∂banditLaw ν π, (ω 0).1 = a ∧ (ω 0).2 = μ :=
    ae_banditLaw_eval_zero_of_first_eq_dirac hπ (p := (· = μ))
      (by rw [hν, ae_dirac_eq]; exact Filter.eventually_pure.2 rfl)
  refine le_antisymm measureReal_le_one ?_
  rw [← probReal_univ (μ := banditLaw ν π)]
  refine le_of_eq (measureReal_congr ?_)
  filter_upwards [hae] with ω hω
  simp only [Set.mem_univ, true_iff]
  refine ⟨1, hn, ?_, ?_⟩
  · simp [pullCount_succ, hω.1]
  · simp [empMean_def, phaseSum_def, pullCount_succ, hω.1, hω.2, hmean]

/-- At the variance proxy `0` the confidence bound fails with `≤` in place of `<`: for a Dirac arm
played in round `0`, `n ≥ 1` and `L > log n`, the event with `≤` has probability one, above
`n * exp (-L)`. -/
example {μ : ℝ} (hν : (ν a : Measure ℝ) = Measure.dirac μ) (hπ : π.first = Measure.dirac a)
    {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : Real.log n < L) :
    ¬ (banditLaw ν π).real {ω | ∃ t ≤ n, pullCount a t ω ≠ 0 ∧
      empMean a t ω + √(2 * ((0 : ℝ≥0) : ℝ) * L / pullCount a t ω) ≤ mean ν a} ≤
        n * exp (-L) := by
  rw [measureReal_exists_empMean_add_sqrt_le_eq_one hν hπ L hn, not_le]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : exp (-L) < (n : ℝ)⁻¹ := by
    rw [← Real.exp_log hn', ← Real.exp_neg]
    exact Real.exp_lt_exp.2 (neg_lt_neg hL)
  calc (n : ℝ) * exp (-L) < n * (n : ℝ)⁻¹ := mul_lt_mul_of_pos_left h hn'
    _ = 1 := mul_inv_cancel₀ hn'.ne'

end DecidableEq

/-! ### A policy that plays a single arm -/

/-- For a policy that plays only the arm `a`, the sum of the first `n` centred rewards has variance
proxy `c * n`: this is `hasSubgaussianMGF_weightedNoise` with the weight `1` at `a` and `0`
elsewhere, `s = {a}` and `V = n`. The proxy is that of a sum of `n` independent `c`-sub-Gaussian
variables. -/
theorem hasSubgaussianMGF_sum_reward_sub_mean_of_playsIn {c : ℝ≥0}
    (hπ : π.PlaysIn fun _ _ ↦ {a})
    (ha : HasSubgaussianMGF (fun x ↦ x - mean ν a) c (ν a : Measure ℝ)) (n : ℕ) :
    HasSubgaussianMGF (fun ω ↦ ∑ t ∈ range n, ((ω t).2 - mean ν a)) (c * n)
      (banditLaw ν π) := by
  classical
  rw [banditLaw_def] at *
  refine (hasSubgaussianMGF_weightedNoise (rewardKernel ν) π (m := mean ν) (s := {a})
    (g := fun _ _ b ↦ if b = a then 1 else 0) (c := c) (V := n) ?_ n
    (fun _ _ _ ↦ measurable_const) (fun _ _ _ _ _ _ ↦ rfl) ?_ ?_).congr ?_
  · simpa only [Set.forall_mem_singleton, rewardKernel_apply] using ha
  · intro _ _ _ b hb
    simp [Set.mem_singleton_iff.not.mp hb]
  · refine .of_forall fun ω ↦ ?_
    calc ∑ t ∈ range n, (if (ω t).1 = a then (1 : ℝ) else 0) ^ 2
        ≤ ∑ _t ∈ range n, (1 : ℝ) := sum_le_sum fun t _ ↦ by split_ifs <;> norm_num
      _ = (n : ℝ≥0) := by simp
  · filter_upwards [ae_forall_mem_of_playsIn _ hπ] with ω hω
    refine sum_congr rfl fun t _ ↦ ?_
    simp [Set.mem_singleton_iff.mp (hω t)]

/-- The deterministic policy that always plays `a` gives the variance proxy `c * n` to the sum of
its first `n` centred rewards. -/
example {c : ℝ≥0} (ha : HasSubgaussianMGF (fun x ↦ x - mean ν a) c (ν a : Measure ℝ)) (n : ℕ) :
    HasSubgaussianMGF (fun ω ↦ ∑ t ∈ range n, ((ω t).2 - mean ν a)) (c * n)
      (banditLaw ν (Policy.deterministic a (fun _ _ ↦ a) fun _ ↦ measurable_const)) :=
  hasSubgaussianMGF_sum_reward_sub_mean_of_playsIn
    (Policy.deterministic_playsIn (fun _ ↦ rfl) fun _ _ ↦ rfl) ha n

/-! ### A weight that reads the reward of its own round -/

/-- The weight at the arm `b` in round `t`: `1` if the reward of round `t` is at least the mean of
`b`, and `-1` otherwise. It is measurable and has square `1`, but it reads round `t` itself. -/
def signWeight (ν : ι → ProbabilityMeasure ℝ) (t : ℕ) (ω : ℕ → ι × ℝ) (b : ι) : ℝ :=
  if mean ν b ≤ (ω t).2 then 1 else -1

omit [Countable ι] [MeasurableSingletonClass ι] in
/-- The weight `signWeight ν t · b` is a measurable function of the trajectory. -/
theorem measurable_signWeight (t : ℕ) (b : ι) : Measurable fun ω ↦ signWeight ν t ω b :=
  Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_const
    measurable_const

omit [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] in
/-- The weight `signWeight` has square `1`. -/
theorem signWeight_sq (t : ℕ) (ω : ℕ → ι × ℝ) (b : ι) : signWeight ν t ω b ^ 2 = 1 := by
  unfold signWeight
  split_ifs <;> norm_num

omit [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] in
/-- The weight of round `0` does not depend on the rounds before `0` only: it is not constant. -/
theorem not_dependsOn_signWeight (b : ι) :
    ¬ DependsOn (fun ω ↦ signWeight ν 0 ω b) (Set.Iio 0) := by
  intro h
  have h' := h (x := fun _ ↦ (b, mean ν b)) (y := fun _ ↦ (b, mean ν b - 1)) (by simp)
  norm_num [signWeight] at h'

omit [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] in
/-- The weight `signWeight` turns the centred reward into its absolute value. -/
theorem signWeight_mul (t : ℕ) (ω : ℕ → ι × ℝ) (b : ι) :
    signWeight ν t ω b * ((ω t).2 - mean ν b) = |(ω t).2 - mean ν b| := by
  unfold signWeight
  split_ifs with h
  · rw [one_mul, abs_of_nonneg (sub_nonneg.2 h)]
  · rw [neg_one_mul, abs_of_neg (sub_neg.2 (not_le.1 h))]

/-- If the policy plays `a` in round `0` and every reward of `a` lies at the distance `d ≠ 0` from
the mean of `a`, the one-round noise weighted by `signWeight` is almost surely the constant `d`,
and it is sub-Gaussian for no variance proxy. All other
hypotheses of `hasSubgaussianMGF_weightedNoise` hold for this weight with `s = Set.univ` and
`V = 1` (`measurable_signWeight`, `signWeight_sq`); the dependence condition fails
(`not_dependsOn_signWeight`). -/
theorem not_hasSubgaussianMGF_signWeight (hπ : π.first = Measure.dirac a) {d : ℝ} (hd : d ≠ 0)
    (hν : ∀ᵐ x ∂(ν a : Measure ℝ), |x - mean ν a| = d) (c : ℝ≥0) :
    ¬ HasSubgaussianMGF
      (fun ω ↦ ∑ t ∈ range 1, signWeight ν t ω (ω t).1 * ((ω t).2 - mean ν (ω t).1)) c
      (banditLaw ν π) := by
  intro h
  have hconst : (fun ω ↦ ∑ t ∈ range 1, signWeight ν t ω (ω t).1 *
      ((ω t).2 - mean ν (ω t).1)) =ᵐ[banditLaw ν π] fun _ ↦ d := by
    filter_upwards [ae_banditLaw_eval_zero_of_first_eq_dirac hπ hν] with ω hω
    rw [sum_range_one, signWeight_mul, hω.1, hω.2]
  have hzero := h.integral_eq_zero
  rw [integral_congr_ae hconst, integral_const, probReal_univ, one_smul] at hzero
  exact hd hzero

/-- The Rademacher law, giving mass `1/2` to each of `1` and `-1`, as the law of an arm. -/
def rademacherArm : ProbabilityMeasure ℝ :=
  ⟨Probability.rademacherMeasure, inferInstance⟩

/-- The law `rademacherArm` is the Rademacher law. -/
theorem rademacherArm_toMeasure :
    (rademacherArm : Measure ℝ) = Probability.rademacherMeasure :=
  (rfl)

/-- The bandit with one Rademacher arm has mean `0`. -/
theorem mean_rademacherArm (b : Unit) : mean (fun _ ↦ rademacherArm) b = 0 :=
  (mean_def _ b).trans (rademacherArm_toMeasure ▸ Probability.integral_id_rademacherMeasure)

/-- The bandit with one Rademacher arm is `1`-sub-Gaussian, but under every policy the one-round
noise weighted by `signWeight` is sub-Gaussian for no variance proxy, in particular not for the
proxy `1 * 1` that `hasSubgaussianMGF_weightedNoise` would give with `V = 1`. Arms with the values
`m ± √c` are covered in the same way by `not_hasSubgaussianMGF_signWeight` with `d = √c`. -/
example (π : Policy Unit) (c : ℝ≥0) :
    (∀ b, HasSubgaussianMGF (fun x ↦ x - mean (fun _ ↦ rademacherArm) b) 1
      ((fun _ : Unit ↦ rademacherArm) b : Measure ℝ)) ∧
    ¬ HasSubgaussianMGF (fun ω ↦ ∑ t ∈ range 1, signWeight (fun _ ↦ rademacherArm) t ω (ω t).1 *
      ((ω t).2 - mean (fun _ ↦ rademacherArm) (ω t).1)) c
      (banditLaw (fun _ ↦ rademacherArm) π) := by
  have hae : ∀ᵐ x ∂Probability.rademacherMeasure, x = 1 ∨ x = -1 :=
    Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id
  refine ⟨fun b ↦ ?_, ?_⟩
  · have h := hasSubgaussianMGF_of_mem_Icc (X := id) (μ := Probability.rademacherMeasure)
      (a := -1) (b := 1) aemeasurable_id (by
        filter_upwards [hae] with x hx
        rcases hx with rfl | rfl <;> norm_num)
    have h2 : (‖(1 : ℝ) - -1‖₊ / 2) ^ 2 = 1 := by
      ext
      norm_num
    simpa only [mean_rademacherArm, rademacherArm_toMeasure, id,
      Probability.integral_id_rademacherMeasure, h2] using h
  · refine not_hasSubgaussianMGF_signWeight (Measure.eq_dirac_of_subsingleton π.first ())
      one_ne_zero ?_ c
    rw [rademacherArm_toMeasure]
    filter_upwards [hae] with x hx
    rcases hx with rfl | rfl <;> norm_num [mean_rademacherArm]

/-! ### An arm outside the sub-Gaussian set -/

/-- If the policy plays `a` in round `0` and the centred reward of `a` has no exponential moment
of order `θ`, the one-round noise with weight `1` is sub-Gaussian for no variance proxy: an arm on
which a weight does not vanish needs the sub-Gaussian hypothesis of
`hasSubgaussianMGF_weightedNoise`. -/
theorem not_hasSubgaussianMGF_of_not_integrable_exp (hπ : π.first = Measure.dirac a) {θ : ℝ}
    (hθ : ¬ Integrable (fun x ↦ exp (θ * (x - mean ν a))) (ν a : Measure ℝ)) (c : ℝ≥0) :
    ¬ HasSubgaussianMGF (fun ω ↦ ∑ t ∈ range 1, ((ω t).2 - mean ν (ω t).1)) c
      (banditLaw ν π) := by
  intro h
  have hint := h.integrable_exp_mul θ
  simp only [sum_range_one] at hint
  have hF : Measurable fun q : ι × ℝ ↦ exp (θ * (q.2 - mean ν q.1)) := by
    have := measurable_of_countable (mean ν)
    fun_prop
  have h' : Integrable (fun q : ι × ℝ ↦ exp (θ * (q.2 - mean ν q.1)))
      ((banditLaw ν π).map (fun ω ↦ ω 0)) :=
    (integrable_map_measure hF.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).2 hint
  rw [banditLaw_map_eval_zero_of_first_eq_dirac hπ,
    (measurableEmbedding_prodMk_left a).integrable_map_iff] at h'
  exact hθ h'

/-- For an arm with the exponential law of rate `1`, which has no exponential moment of order
`θ ≥ 1`, the one-round noise with weight `1` is sub-Gaussian for no variance proxy. -/
example (hν : (ν a : Measure ℝ) = expMeasure 1)
    (hπ : π.first = Measure.dirac a) (c : ℝ≥0) :
    ¬ HasSubgaussianMGF (fun ω ↦ ∑ t ∈ range 1, ((ω t).2 - mean ν (ω t).1)) c
      (banditLaw ν π) :=
  not_hasSubgaussianMGF_of_not_integrable_exp hπ (θ := 1)
    (by rw [hν, Probability.integrable_exp_mul_sub_expMeasure_iff one_pos]; exact lt_irrefl 1) c

end TauCeti.Examples.BanditWeightedNoise
