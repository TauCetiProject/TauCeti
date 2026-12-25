/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Bandit.Stochastic
public import TauCeti.Probability.Distributions.Cauchy.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Dirac

/-!
# Checks of the statistics and the regret of stochastic bandits

This file tests the definitions of `TauCeti.Probability.Bandit.Stochastic` on small cases.

* `pullCount` and `empMean` on the trajectory with arms `0, 1, 0, 0` and rewards `2, 5, 4, 7`:
  only the rounds strictly before `t` count, the pull counts add up to `t`, and the empirical
  mean divides by the number of plays of the arm, not by the number of rounds, and is `0` at an
  arm that has not been played.
* `mean` and `gap`: for three Dirac arms at `1, 3, 3` the gaps are `2, 0, 0`, with two optimal
  arms; the mean of a Gaussian law is its location, whatever its variance, so Gaussian arms with
  one location and different variances all have gap `0`.
* The regret decomposition `TauCeti.Bandit.regret_eq_sum_gap_mul_integral_pullCount` needs
  finite means. Take arm `0` with the standard Cauchy law and arm `1` with the Dirac law at `1`,
  and the policy that plays arm `0` in round `0` and arm `1` afterwards. The Bochner integral
  gives arm `0` the mean `0`, so the gaps are `1, 0` and the right side of the decomposition is
  `1`. The sum of the rewards is not integrable, so its integral is `0` and the regret after
  `n ≥ 1` rounds is `n`; the two sides differ from `n = 2` on.

The definitions are those of T. Lattimore and C. Szepesvári, *Bandit Algorithms* (2020),
Section 4.5, and the decomposition is their Lemma 4.5.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory TauCeti.Bandit
open scoped NNReal

namespace TauCeti.Examples.BanditStochastic

/-! ### Pull counts and empirical means on a fixed trajectory -/

/-- The trajectory over three arms with arms `0, 1, 0, 0` and rewards `2, 5, 4, 7` in the rounds
`0` to `3`. Every later round repeats round `3`. -/
private def traj (t : ℕ) : Fin 3 × ℝ :=
  if t = 0 then (0, 2) else if t = 1 then (1, 5) else if t = 2 then (0, 4) else (0, 7)

-- Each check unfolds `pullCount`, `empMean` and `phaseSum` into sums over the first rounds.

/-- Before round `3`, arm `0` is played in the rounds `0` and `2`, and arm `1` in round `1`. -/
example : pullCount 0 3 traj = 2 ∧ pullCount 1 3 traj = 1 := by
  simp [pullCount_eq_sum, sum_range_succ, traj]

/-- Counting the rounds `s ≤ 3` instead of `s < 3` would give arm `0` three plays. -/
example : ∑ s ∈ range (3 + 1), (if (traj s).1 = 0 then 1 else 0) = 3 := by
  simp [sum_range_succ, traj]

/-- Before round `4`, arm `0` has three plays and arm `1` one, and the counts add up to `4`. -/
example : pullCount 0 4 traj = 3 ∧ pullCount 1 4 traj = 1 ∧ ∑ a, pullCount a 4 traj = 4 := by
  refine ⟨?_, ?_, sum_pullCount⟩ <;> simp [pullCount_eq_sum, sum_range_succ, traj]

/-- Counting the rounds `s < 4` in which the arm is *not* played would give `1` and `3`. -/
example : ∑ s ∈ range 4, (if (traj s).1 ≠ 0 then 1 else 0) = 1 ∧
    ∑ s ∈ range 4, (if (traj s).1 ≠ 1 then 1 else 0) = 3 := by
  simp [sum_range_succ, traj]

/-- No arm is played before round `0`, and the third arm is not played before round `4`. -/
example : (∀ a, pullCount a 0 traj = 0) ∧ pullCount 2 4 traj = 0 :=
  ⟨fun _ ↦ pullCount_zero, by simp [pullCount_eq_sum, sum_range_succ, traj]⟩

/-- The rewards of arm `0` before round `3` are `2` and `4`, with mean `3`. -/
example : empMean 0 3 traj = 3 := by
  simp [empMean_def, phaseSum_def, pullCount_eq_sum, sum_range_succ, traj]
  norm_num

/-- Dividing the sum of the rewards of arm `0` by the number of rounds would give `2`. -/
example : phaseSum 0 0 3 traj / 3 = 2 := by
  simp [phaseSum_def, sum_range_succ, traj]
  norm_num

/-- Before round `3` arm `1` has the single reward `5`, and before round `1` arm `0` has the single
reward `2`. -/
example : empMean 1 3 traj = 5 ∧ empMean 0 1 traj = 2 := by
  simp [empMean_def, phaseSum_def, pullCount_eq_sum, sum_range_succ, traj]

/-- Before round `0` the empirical mean of arm `0` is `0`; counting the rounds `s ≤ 0` would give
it the reward `2` of round `0`. -/
example : empMean 0 0 traj = 0 ∧
    (∑ s ∈ range (0 + 1), if (traj s).1 = 0 then (traj s).2 else 0) /
      (∑ s ∈ range (0 + 1), if (traj s).1 = 0 then (1 : ℝ) else 0) = 2 :=
  ⟨empMean_zero, by simp [traj]⟩

/-- Arm `1` is not played before round `1`, so its empirical mean there is `0`, not the reward of
a later round. -/
example : empMean 1 1 traj = 0 := by
  simp [empMean_def, phaseSum_def, pullCount_eq_sum, traj]

/-! ### Means and gaps -/

/-- The bandit with three Dirac arms at `1`, `3` and `3`. -/
private def diracArms : Fin 3 → ProbabilityMeasure ℝ :=
  ![diracProba 1, diracProba 3, diracProba 3]

/-- The means of the three Dirac arms are their atoms. -/
private theorem mean_diracArms : mean diracArms = ![1, 3, 3] := by
  ext a
  fin_cases a <;> simp [mean_def, diracArms, diracProba_toMeasure]

/-- The largest mean of the three Dirac arms is `3`. -/
private theorem sup'_mean_diracArms : univ.sup' univ_nonempty (mean diracArms) = 3 := by
  refine le_antisymm (sup'_le _ _ fun b _ ↦ ?_) ?_
  · fin_cases b <;> norm_num [mean_diracArms]
  · exact le_sup'_of_le _ (mem_univ 1) (by simp [mean_diracArms])

/-- The gaps of the three Dirac arms are `2, 0, 0`: two arms are optimal. -/
example : gap diracArms = ![2, 0, 0] := by
  ext a
  rw [gap_def, sup'_mean_diracArms]
  fin_cases a <;> norm_num [mean_diracArms]

/-- Subtracting the largest mean from the mean of each arm, the reversed sign, would give
`-2, 0, 0`. -/
example : (fun a ↦ mean diracArms a - univ.sup' univ_nonempty (mean diracArms)) = ![-2, 0, 0] := by
  ext a
  rw [sup'_mean_diracArms]
  fin_cases a <;> norm_num [mean_diracArms]

/-- The mean of an arm with the Gaussian law `gaussianReal m v` is `m`, also for `v = 0`. -/
example {ι : Type*} {ν : ι → ProbabilityMeasure ℝ} {a : ι} {m : ℝ} {v : ℝ≥0}
    (ha : (ν a : Measure ℝ) = gaussianReal m v) : mean ν a = m := by
  rw [mean_def, ha, integral_id_gaussianReal]

/-- The Gaussian arms of location `0` and variances `1` and `9`. -/
private def gaussianArms : Fin 2 → ProbabilityMeasure ℝ :=
  ![⟨gaussianReal 0 1, inferInstance⟩, ⟨gaussianReal 0 9, inferInstance⟩]

/-- The gaps of the Gaussian arms of location `0` and variances `1` and `9` are `0, 0`: a gap
compares means, not variances. -/
example : gap gaussianArms = 0 := by
  have hmean : mean gaussianArms = 0 := by
    ext a
    fin_cases a <;> simp [mean_def, gaussianArms, integral_id_gaussianReal]
  ext a
  rw [Pi.zero_apply, gap_eq_zero_iff, hmean]
  exact fun _ ↦ le_rfl

/-! ### The regret after zero rounds -/

/-- After `0` rounds both sides of the regret decomposition are `0`. -/
example {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι]
    [Nonempty ι] [DecidableEq ι] (ν : ι → ProbabilityMeasure ℝ) (π : Policy ι) :
    regret ν π 0 = 0 ∧ ∑ a, gap ν a * ∫ ω, (pullCount a 0 ω : ℝ) ∂banditLaw ν π = 0 := by
  simp

/-! ### The regret decomposition needs finite means -/

/-- The bandit whose arm `0` has the standard Cauchy law and whose arm `1` has the Dirac law at
`1`. -/
def cauchyArms : Fin 2 → ProbabilityMeasure ℝ :=
  ![⟨cauchyMeasure 0 1, inferInstance⟩, diracProba 1]

/-- The policy that plays arm `0` in round `0` and arm `1` in every later round. -/
def zeroThenOne : Policy (Fin 2) :=
  Policy.deterministic 0 (fun _ _ ↦ 1) fun _ ↦ measurable_const

/-- Arm `0` of `cauchyArms` has the standard Cauchy law. -/
@[simp]
theorem cauchyArms_zero : (cauchyArms 0 : Measure ℝ) = cauchyMeasure 0 1 := (rfl)

/-- Arm `1` of `cauchyArms` has the Dirac law at `1`. -/
@[simp]
theorem cauchyArms_one : (cauchyArms 1 : Measure ℝ) = Measure.dirac 1 := by
  simp [cauchyArms, diracProba_toMeasure]

/-- The policy `zeroThenOne` plays arm `0` in round `0`. -/
@[simp]
theorem zeroThenOne_first : zeroThenOne.first = Measure.dirac 0 := by
  rw [zeroThenOne, Policy.deterministic_first]

/-- The policy `zeroThenOne` plays arm `1` in every round after round `0`, whatever the history. -/
@[simp]
theorem zeroThenOne_next (n : ℕ) :
    zeroThenOne.next n = Kernel.deterministic (fun _ ↦ 1) measurable_const := by
  rw [zeroThenOne, Policy.deterministic_next]

/-- Arm `0` of `cauchyArms` has no finite mean. -/
theorem not_integrable_cauchyArms_zero : ¬ Integrable (fun x ↦ x) (cauchyArms 0 : Measure ℝ) := by
  rw [cauchyArms_zero]
  exact TauCeti.Probability.not_integrable_id_cauchyMeasure 0 one_ne_zero

/-- The Bochner integral gives arm `0` of `cauchyArms` the mean `0`; arm `1` has mean `1`. -/
theorem mean_cauchyArms : mean cauchyArms = ![0, 1] := by
  ext a
  fin_cases a
  · simpa [mean_def] using integral_undef not_integrable_cauchyArms_zero
  · simp [mean_def]

/-- The largest mean of `cauchyArms` is `1`. -/
theorem sup'_mean_cauchyArms : univ.sup' univ_nonempty (mean cauchyArms) = 1 := by
  refine le_antisymm (sup'_le _ _ fun b _ ↦ ?_) ?_
  · fin_cases b <;> norm_num [mean_cauchyArms]
  · exact le_sup'_of_le _ (mem_univ 1) (by simp [mean_cauchyArms])

/-- The gaps of `cauchyArms` are `1, 0`. -/
theorem gap_cauchyArms : gap cauchyArms = ![1, 0] := by
  ext a
  rw [gap_def, sup'_mean_cauchyArms]
  fin_cases a <;> norm_num [mean_cauchyArms]

/-- Almost surely, `zeroThenOne` plays arm `0` in round `0` and arm `1` in every later round. -/
theorem ae_arm_zeroThenOne :
    ∀ᵐ ω ∂banditLaw cauchyArms zeroThenOne, (ω 0).1 = 0 ∧ ∀ t, (ω (t + 1)).1 = 1 := by
  have h := ae_forall_mem_of_playsIn (fun _ ↦ rewardKernel cauchyArms)
    (Policy.deterministic_playsIn (S := fun t _ ↦ if t = 0 then {0} else {1})
      (a₀ := (0 : Fin 2)) (f := fun _ _ ↦ 1) (hf := fun _ ↦ measurable_const)
      (fun _ ↦ by simp) fun _ _ ↦ by simp)
  rw [banditLaw_def]
  filter_upwards [h] with ω hω
  exact ⟨by simpa using hω 0, fun t ↦ by simpa using hω (t + 1)⟩

/-- Every reward after round `0` has the Dirac law at `1`: it is drawn from arm `1`. -/
theorem map_reward_succ_zeroThenOne (t : ℕ) :
    (banditLaw cauchyArms zeroThenOne).map (fun ω ↦ (ω (t + 1)).2) = Measure.dirac 1 := by
  have h := ae_arm_zeroThenOne
  rw [banditLaw_def] at h ⊢
  rw [envLaw_map_reward_of_ae_arm_eq _ _ (h.mono fun _ hω ↦ hω.2 t), rewardKernel_apply,
    cauchyArms_one]

/-- The reward of round `0` has the standard Cauchy law: it is drawn from arm `0`. -/
theorem map_reward_zero_zeroThenOne :
    (banditLaw cauchyArms zeroThenOne).map (fun ω ↦ (ω 0).2) = cauchyMeasure 0 1 := by
  have h := ae_arm_zeroThenOne
  rw [banditLaw_def] at h ⊢
  rw [envLaw_map_reward_of_ae_arm_eq _ _ (h.mono fun _ hω ↦ hω.1), rewardKernel_apply,
    cauchyArms_zero]

/-- Almost surely, every reward after round `0` is `1`. -/
theorem ae_reward_succ_zeroThenOne :
    ∀ᵐ ω ∂banditLaw cauchyArms zeroThenOne, ∀ t, (ω (t + 1)).2 = 1 := by
  refine ae_all_iff.2 fun t ↦ ?_
  have h : ∀ᵐ x ∂(banditLaw cauchyArms zeroThenOne).map (fun ω ↦ (ω (t + 1)).2), x = 1 := by
    rw [map_reward_succ_zeroThenOne, ae_dirac_iff (measurableSet_singleton 1)]
  exact ae_of_ae_map (measurable_snd.comp (measurable_pi_apply _)).aemeasurable h

/-- The reward of round `0` is drawn from the Cauchy arm, so it is not integrable. -/
theorem not_integrable_reward_zero_zeroThenOne :
    ¬ Integrable (fun ω ↦ (ω 0).2) (banditLaw cauchyArms zeroThenOne) := by
  intro h
  have h' : Integrable id ((banditLaw cauchyArms zeroThenOne).map (fun ω ↦ (ω 0).2)) :=
    (integrable_map_measure aestronglyMeasurable_id
      (measurable_snd.comp (measurable_pi_apply 0)).aemeasurable).2 h
  rw [map_reward_zero_zeroThenOne] at h'
  exact TauCeti.Probability.not_integrable_id_cauchyMeasure 0 one_ne_zero h'

/-- From one round on, the sum of the rewards is not integrable. -/
theorem not_integrable_sum_reward_zeroThenOne {n : ℕ} (hn : 1 ≤ n) :
    ¬ Integrable (fun ω ↦ ∑ t ∈ range n, (ω t).2) (banditLaw cauchyArms zeroThenOne) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  intro h
  refine not_integrable_reward_zero_zeroThenOne ((h.sub (integrable_const (k : ℝ))).congr ?_)
  filter_upwards [ae_reward_succ_zeroThenOne] with ω hω
  simp [sum_range_succ', hω]

/-- From one round on, the regret of `zeroThenOne` on `cauchyArms` after `n` rounds is `n`: the
largest mean is `1`, and the expected sum of the rewards is `0` by the convention for
non-integrable functions. -/
theorem regret_cauchyArms_zeroThenOne {n : ℕ} (hn : 1 ≤ n) :
    regret cauchyArms zeroThenOne n = n := by
  rw [regret_def, sup'_mean_cauchyArms, integral_undef (not_integrable_sum_reward_zeroThenOne hn),
    mul_one, sub_zero]

/-- From one round on, the right side of the regret decomposition for `zeroThenOne` on
`cauchyArms` is `1`: arm `0`, of gap `1`, is played exactly once, and arm `1` has gap `0`. -/
theorem sum_gap_mul_integral_pullCount_cauchyArms_zeroThenOne {n : ℕ} (hn : 1 ≤ n) :
    ∑ a, gap cauchyArms a * ∫ ω, (pullCount a n ω : ℝ) ∂banditLaw cauchyArms zeroThenOne = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hcount : ∀ᵐ ω ∂banditLaw cauchyArms zeroThenOne, (pullCount 0 (k + 1) ω : ℝ) = 1 := by
    filter_upwards [ae_arm_zeroThenOne] with ω hω
    rw [pullCount_eq_sum, sum_range_succ']
    simp [hω.1, hω.2]
  rw [Fin.sum_univ_two, gap_cauchyArms, integral_congr_ae hcount]
  simp

/-- The regret decomposition fails without finite means: from two rounds on, the regret of
`zeroThenOne` on `cauchyArms` differs from the sum over the arms of the gap times the expected pull
count. -/
theorem regret_ne_sum_gap_mul_integral_pullCount {n : ℕ} (hn : 2 ≤ n) :
    regret cauchyArms zeroThenOne n ≠
      ∑ a, gap cauchyArms a * ∫ ω, (pullCount a n ω : ℝ) ∂banditLaw cauchyArms zeroThenOne := by
  rw [regret_cauchyArms_zeroThenOne (by omega),
    sum_gap_mul_integral_pullCount_cauchyArms_zeroThenOne (by omega)]
  exact_mod_cast (by omega : n ≠ 1)

end TauCeti.Examples.BanditStochastic
