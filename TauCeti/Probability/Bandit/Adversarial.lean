/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Bandit.Stochastic
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Dirac

/-!
# Oblivious adversarial bandits and their regret

An oblivious adversary fixes, before the interaction, a reward table `x : ℕ → ι → ℝ`: the reward
of round `t` at the arm `a` is `x t a`, whatever the learner has done before. Its environment
draws the reward of round `t` from the point mass at `x t` of the arm played, and the regret of a
policy against it compares the expected sum of its rewards with the best single arm in hindsight.

## Main definitions

* `TauCeti.Bandit.advEnv x`: the environment of the oblivious adversary with reward table `x`, the
  deterministic kernel of `x t` in round `t`, for countable `ι` with measurable singletons.
* `TauCeti.Bandit.advRegret x π n`: the largest total reward `∑ t < n, x t a` of a single arm minus
  the expected sum of the rewards of the rounds `t < n` of the interaction of `π` with `advEnv x`,
  for finite nonempty `ι`.

## Main statements

* `TauCeti.Bandit.ae_reward_eq_advEnv`: almost surely, the reward of every round is the entry of
  the table at the arm played.
* `TauCeti.Bandit.integral_sum_reward_advEnv`: the expected sum of the rewards of the rounds
  `t < n` is `∑ t < n, ∑ a, x t a * P (A_t = a)`.
* `TauCeti.Bandit.advRegret_le_iff`: the regret is at most `r` exactly when, for every arm `i`, the
  total reward of `i` exceeds the expected sum of the rewards by at most `r`.
* `TauCeti.Bandit.envLaw_advEnv_const`, `TauCeti.Bandit.advRegret_const`: against a table that does
  not depend on the round, the interaction is that with the stochastic bandit of point masses at
  the entries, and the regret against the table is the regret on that bandit.

## References

* T. Lattimore and C. Szepesvári, *Bandit Algorithms* (2020), Section 11.1 and equation (11.1).
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory

namespace TauCeti.Bandit

variable {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

section Env

/-- The environment of the oblivious adversary with reward table `x`: the reward of round `t` at
the arm `a` is `x t a`, given by the deterministic kernel of `x t`. -/
def advEnv (x : ℕ → ι → ℝ) (t : ℕ) : Kernel ι ℝ :=
  Kernel.deterministic (x t) (measurable_of_countable _)

variable (x : ℕ → ι → ℝ)

/-- Unfolding `TauCeti.Bandit.advEnv`. -/
theorem advEnv_def (t : ℕ) : advEnv x t = Kernel.deterministic (x t) (measurable_of_countable _) :=
  (rfl)

/-- The reward law of the arm `a` in round `t` against the table `x` is the point mass at
`x t a`. -/
@[simp]
theorem advEnv_apply (t : ℕ) (a : ι) : advEnv x t a = Measure.dirac (x t a) := by
  rw [advEnv_def, Kernel.deterministic_apply]

instance (t : ℕ) : IsMarkovKernel (advEnv x t) := by
  rw [advEnv_def]
  infer_instance

variable (π : Policy ι)

/-- Against the table `x`, the arm and reward of round `t` have the law of the arm `a` of round `t`
pushed forward along `a ↦ (a, x t a)`. -/
theorem envLaw_advEnv_map_eval (t : ℕ) :
    (envLaw (advEnv x) π).map (fun ω ↦ ω t) =
      ((envLaw (advEnv x) π).map (fun ω ↦ (ω t).1)).map (fun a ↦ (a, x t a)) := by
  rw [envLaw_map_eval, advEnv_def, Measure.compProd_deterministic]

/-- Against the table `x`, almost surely the reward of every round `t` is the entry `x t a` at the
arm `a` played in round `t`. -/
theorem ae_reward_eq_advEnv : ∀ᵐ ω ∂envLaw (advEnv x) π, ∀ t, (ω t).2 = x t (ω t).1 := by
  refine ae_all_iff.2 fun t ↦ ?_
  have hs : MeasurableSet {p : ι × ℝ | p.2 = x t p.1} :=
    measurableSet_eq_fun measurable_snd ((measurable_of_countable (x t)).comp measurable_fst)
  have h : ∀ᵐ p ∂(envLaw (advEnv x) π).map (fun ω ↦ ω t), p.2 = x t p.1 := by
    rw [envLaw_advEnv_map_eval, ae_map_iff (by fun_prop) hs]
    exact ae_of_all _ fun _ ↦ rfl
  exact ae_of_ae_map (measurable_pi_apply t).aemeasurable h

/-- Against a reward table `y` that does not depend on the round, the environment of the
oblivious adversary is the reward kernel of the stochastic bandit of point masses at `y`. -/
theorem advEnv_const (y : ι → ℝ) :
    advEnv (fun _ ↦ y) = fun _ ↦ rewardKernel (fun a ↦ diracProba (y a)) := by
  funext t
  ext1 a
  rw [advEnv_apply, rewardKernel_apply, diracProba_toMeasure]

/-- Against a reward table `y` that does not depend on the round, the law of the interaction is
the law of the stochastic bandit of point masses at `y`. -/
theorem envLaw_advEnv_const (y : ι → ℝ) :
    envLaw (advEnv fun _ ↦ y) π = banditLaw (fun a ↦ diracProba (y a)) π := by
  simp only [advEnv_const, banditLaw_def]

section Finite

/-- With finitely many arms, the reward of every round against the table `x` is integrable. -/
theorem integrable_reward_advEnv [Finite ι] (t : ℕ) :
    Integrable (fun ω ↦ (ω t).2) (envLaw (advEnv x) π) := by
  refine integrable_arm_reward (advEnv x) π (t := t) (F := fun _ y ↦ y) fun a ↦ ?_
  rw [advEnv_apply]
  exact integrable_dirac (by simp)

variable [Fintype ι]

/-- With finitely many arms, the expected reward of round `t` against the table `x` is the sum over
the arms `a` of `x t a` times the probability that round `t` plays `a`. -/
theorem integral_reward_advEnv (t : ℕ) :
    ∫ ω, (ω t).2 ∂envLaw (advEnv x) π =
      ∑ a, x t a * (envLaw (advEnv x) π).real ((fun ω ↦ (ω t).1) ⁻¹' {a}) := by
  rw [integral_arm_reward (advEnv x) π (t := t) (F := fun _ y ↦ y)
    fun a ↦ by rw [advEnv_apply]; exact integrable_dirac (by simp)]
  simp_rw [advEnv_apply, integral_dirac, smul_eq_mul, mul_comm]

/-- With finitely many arms, the expected sum of the rewards of the rounds `t < n` against the
table `x` is `∑ t < n, ∑ a, x t a * P (A_t = a)`. -/
theorem integral_sum_reward_advEnv (n : ℕ) :
    ∫ ω, ∑ t ∈ range n, (ω t).2 ∂envLaw (advEnv x) π =
      ∑ t ∈ range n, ∑ a, x t a * (envLaw (advEnv x) π).real ((fun ω ↦ (ω t).1) ⁻¹' {a}) := by
  rw [integral_finsetSum _ fun t _ ↦ integrable_reward_advEnv x π t]
  exact sum_congr rfl fun t _ ↦ integral_reward_advEnv x π t

end Finite

end Env

/-! ### Regret against an oblivious adversary -/

section Regret

variable [Fintype ι] [Nonempty ι]

/-- The regret of the policy `π` against the oblivious adversary with reward table `x` after `n`
rounds: the largest total reward `∑ t < n, x t a` of a single arm `a` minus the expected sum of
the rewards of the rounds `t < n`. -/
def advRegret (x : ℕ → ι → ℝ) (π : Policy ι) (n : ℕ) : ℝ :=
  univ.sup' univ_nonempty (fun a ↦ ∑ t ∈ range n, x t a) -
    ∫ ω, ∑ t ∈ range n, (ω t).2 ∂envLaw (advEnv x) π

variable (x : ℕ → ι → ℝ) (π : Policy ι)

/-- Unfolding `TauCeti.Bandit.advRegret`. -/
theorem advRegret_def (n : ℕ) : advRegret x π n =
    univ.sup' univ_nonempty (fun a ↦ ∑ t ∈ range n, x t a) -
      ∫ ω, ∑ t ∈ range n, (ω t).2 ∂envLaw (advEnv x) π :=
  (rfl)

/-- The regret against `x` after `0` rounds is `0`. -/
@[simp]
theorem advRegret_zero : advRegret x π 0 = 0 := by
  simp only [advRegret_def, sum_range_zero, sup'_const, integral_zero, sub_zero]

/-- The regret against `x` after `n` rounds is the largest total reward of a single arm minus
`∑ t < n, ∑ a, x t a * P (A_t = a)`. -/
theorem advRegret_eq_sub_sum (n : ℕ) : advRegret x π n =
    univ.sup' univ_nonempty (fun a ↦ ∑ t ∈ range n, x t a) -
      ∑ t ∈ range n, ∑ a, x t a * (envLaw (advEnv x) π).real ((fun ω ↦ (ω t).1) ⁻¹' {a}) := by
  rw [advRegret_def, integral_sum_reward_advEnv]

/-- The regret against `x` after `n` rounds is at most `r` exactly when, for every arm `i`, the
total reward of `i` minus the expected sum of the rewards of the rounds `t < n` is at most `r`. -/
theorem advRegret_le_iff {n : ℕ} {r : ℝ} : advRegret x π n ≤ r ↔
    ∀ i, ∑ t ∈ range n, x t i - ∫ ω, ∑ t ∈ range n, (ω t).2 ∂envLaw (advEnv x) π ≤ r := by
  simp [advRegret_def]

/-- For every arm `i`, the total reward of `i` minus the expected sum of the rewards of the rounds
`t < n` is at most the regret against `x` after `n` rounds. -/
theorem sum_sub_integral_le_advRegret (i : ι) (n : ℕ) :
    ∑ t ∈ range n, x t i - ∫ ω, ∑ t ∈ range n, (ω t).2 ∂envLaw (advEnv x) π ≤
      advRegret x π n :=
  (advRegret_le_iff x π).1 le_rfl i

/-- Against a reward table `y` that does not depend on the round, the regret after `n` rounds is
the regret on the stochastic bandit of point masses at `y`. -/
theorem advRegret_const (y : ι → ℝ) (n : ℕ) :
    advRegret (fun _ ↦ y) π n = regret (fun a ↦ diracProba (y a)) π n := by
  have hmean : mean (fun a ↦ diracProba (y a)) = y := funext (mean_diracProba y)
  rw [advRegret_def, regret_def, envLaw_advEnv_const, hmean, mul_comm,
    sup'_mul₀ (Nat.cast_nonneg n)]
  simp_rw [sum_const, card_range, nsmul_eq_mul, mul_comm (n : ℝ)]

end Regret

end TauCeti.Bandit
