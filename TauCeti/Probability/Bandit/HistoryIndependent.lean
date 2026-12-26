/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.MeasureTheory.Measure.Dirac
public import TauCeti.Probability.Bandit.Policy

/-!
# Policies that ignore the history, and the one-armed bandit

A bandit policy *ignores the history* when it draws the arm of round `0` from a law `μ 0` and the
arm of every round `n + 1` from a law `μ (n + 1)` fixed in advance, whatever was played and observed
before. Its interaction with an environment `ρ` then has no feedback, and the rounds are
independent: `TauCeti.Bandit.envLaw_eq_infinitePi_of_const` identifies `envLaw ρ π` with the product
measure `Measure.infinitePi (fun t ↦ μ t ⊗ₘ ρ t)`. Hence the arm and reward pairs of the rounds are
independent (`TauCeti.Bandit.iIndepFun_envLaw_of_const`), and so are the arms and the rewards
(`TauCeti.Bandit.iIndepFun_arm_envLaw_of_const`, `TauCeti.Bandit.iIndepFun_reward_envLaw_of_const`),
whatever the law of the first arm.

The arm of round `t` has law `μ t` (`TauCeti.Bandit.envLaw_map_arm_of_const`); for a round `n + 1`
it is enough that the policy ignores the history in that round
(`TauCeti.Bandit.envLaw_map_arm_succ_of_const`). The laws of the pair and of the reward of the round
follow from the law of its arm, as for every policy, by `TauCeti.Bandit.envLaw_map_eval` and
`TauCeti.Bandit.envLaw_map_reward`.

With a single arm there is exactly one policy (`TauCeti.Bandit.Policy.instUnique`), and it ignores
the history. So the rewards of a one-armed bandit are independent, the reward of round `t` with law
`ρ t` at the arm (`TauCeti.Bandit.iIndepFun_reward_envLaw_of_unique`,
`TauCeti.Bandit.envLaw_map_reward_of_unique`): a one-armed bandit is a sequence of independent
observations.

The identification of the law rests on
`ProbabilityTheory.Kernel.trajMeasure_const`: the Ionescu-Tulcea trajectory measure of constant
kernels is the product measure.

See T. Lattimore and C. Szepesvári, *Bandit Algorithms* (2020), Section 4.6, for the law of the
interaction, and Section 4.7 for its construction by the Ionescu-Tulcea theorem.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Bandit

variable {ι : Type*} [MeasurableSpace ι] (ρ : ℕ → Kernel ι ℝ) {π : Policy ι}

/-- If the policy draws the arm of round `n + 1` from a law `ν` that does not depend on the
history, the joint step draws the arm and reward of round `n + 1` from `ν ⊗ₘ ρ (n + 1)`, whatever
the history. -/
theorem envStep_eq_const_of_next_eq_const {n : ℕ} {ν : Measure ι}
    (hnext : π.next n = Kernel.const _ ν) :
    envStep ρ π n = Kernel.const _ (ν ⊗ₘ ρ (n + 1)) := by
  rw [envStep_def, hnext, Kernel.const_compProd_prodMkLeft]

variable [∀ t, IsMarkovKernel (ρ t)]

section HistoryIndependent

/-- If the policy draws the arm of round `n + 1` from a law `ν` that does not depend on the
history, that arm has law `ν`, whatever the policy does in the other rounds. -/
theorem envLaw_map_arm_succ_of_const {n : ℕ} {ν : Measure ι}
    (hnext : π.next n = Kernel.const _ ν) :
    (envLaw ρ π).map (fun ω ↦ (ω (n + 1)).1) = ν := by
  calc
    _ = ((envLaw ρ π).map (fun ω ↦ (Preorder.frestrictLe n ω, (ω (n + 1)).1))).snd :=
      (Measure.map_map measurable_snd (by fun_prop)).symm
    _ = ν := by
      rw [envLaw_map_history_arm_succ, Measure.snd_compProd, hnext, Measure.const_comp,
        measure_univ, one_smul]

section ProductLaw

variable {μ : ℕ → Measure ι}
variable (hfirst : π.first = μ 0) (hnext : ∀ n, π.next n = Kernel.const _ (μ (n + 1)))
include hfirst hnext

/-- Under a policy that ignores the history, the arm of round `t` has law `μ t`. -/
theorem envLaw_map_arm_of_const (t : ℕ) : (envLaw ρ π).map (fun ω ↦ (ω t).1) = μ t := by
  cases t with
  | zero => rw [envLaw_map_arm_zero, hfirst]
  | succ n => exact envLaw_map_arm_succ_of_const ρ (hnext n)

include ρ in
/-- The laws from which a policy that ignores the history draws its arms are probability
measures. -/
private theorem isProbabilityMeasure_of_const (t : ℕ) : IsProbabilityMeasure (μ t) := by
  rw [← envLaw_map_arm_of_const ρ hfirst hnext t]
  infer_instance

/-- **The law of a policy that ignores the history is a product measure.** If the policy draws
the arm of round `t` from a law `μ t` fixed in advance, the law of its interaction with the
environment `ρ` is the product of the laws `μ t ⊗ₘ ρ t` of the arm and reward of the rounds. -/
theorem envLaw_eq_infinitePi_of_const :
    envLaw ρ π = Measure.infinitePi (fun t ↦ μ t ⊗ₘ ρ t) := by
  have := isProbabilityMeasure_of_const ρ hfirst hnext
  rw [envLaw_def, hfirst]
  -- The joint steps are the constant kernels of the product, so `trajMeasure_const` applies.
  rw [← Kernel.trajMeasure_const (fun t ↦ μ t ⊗ₘ ρ t)]
  congr 1
  exact funext fun n ↦ envStep_eq_const_of_next_eq_const ρ (hnext n)

end ProductLaw

variable {ν : ℕ → Measure ι} (hnext : ∀ n, π.next n = Kernel.const _ (ν n))
include hnext

/-- Under a policy that ignores the history, the arm and reward pairs of the rounds are
independent, whatever the law of the first arm. -/
theorem iIndepFun_envLaw_of_const : iIndepFun (fun t (ω : ℕ → ι × ℝ) ↦ ω t) (envLaw ρ π) := by
  -- The arms are drawn from the first law of the policy, then from the laws `ν n`.
  let μ : ℕ → Measure ι := fun | 0 => π.first | n + 1 => ν n
  have hlaw : envLaw ρ π = Measure.infinitePi (fun t ↦ μ t ⊗ₘ ρ t) :=
    envLaw_eq_infinitePi_of_const ρ rfl hnext
  have := isProbabilityMeasure_of_const ρ (μ := μ) rfl hnext
  rw [hlaw]
  exact iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id

/-- Under a policy that ignores the history, the arms of the rounds are independent, whatever the
law of the first arm. -/
theorem iIndepFun_arm_envLaw_of_const :
    iIndepFun (fun t (ω : ℕ → ι × ℝ) ↦ (ω t).1) (envLaw ρ π) :=
  (iIndepFun_envLaw_of_const ρ hnext).comp (fun _ ↦ Prod.fst) fun _ ↦ measurable_fst

/-- Under a policy that ignores the history, the rewards of the rounds are independent, whatever
the law of the first arm. -/
theorem iIndepFun_reward_envLaw_of_const :
    iIndepFun (fun t (ω : ℕ → ι × ℝ) ↦ (ω t).2) (envLaw ρ π) :=
  (iIndepFun_envLaw_of_const ρ hnext).comp (fun _ ↦ Prod.snd) fun _ ↦ measurable_snd

end HistoryIndependent

section OneArm

variable [Unique ι]

/-- With a single arm there is exactly one policy: it plays that arm in every round. -/
instance Policy.instUnique : Unique (Policy ι) where
  default :=
    { first := Measure.dirac default
      next := fun _ ↦ Kernel.const _ (Measure.dirac default)
      isProbabilityMeasure_first := inferInstance
      isMarkovKernel_next := fun _ ↦ inferInstance }
  uniq _ := Policy.ext (Measure.eq_dirac_of_subsingleton _ _)
    fun _ ↦ Kernel.ext fun _ ↦ Measure.eq_dirac_of_subsingleton _ _

/-- A policy on a single arm ignores the history: its kernels are constant, equal to the point
mass at the arm. -/
theorem Policy.next_eq_const_of_unique (π : Policy ι) (n : ℕ) :
    π.next n = Kernel.const _ (Measure.dirac default) :=
  Kernel.ext fun _ ↦ Measure.eq_dirac_of_subsingleton _ _

/-- **The law of a one-armed bandit.** With a single arm, the law of the interaction of any policy
with `ρ` is the product measure of the laws `dirac default ⊗ₘ ρ t` of the rounds. -/
theorem envLaw_eq_infinitePi_of_unique (π : Policy ι) :
    envLaw ρ π = Measure.infinitePi (fun t ↦ Measure.dirac default ⊗ₘ ρ t) :=
  envLaw_eq_infinitePi_of_const ρ (μ := fun _ ↦ Measure.dirac default)
    (Measure.eq_dirac_of_subsingleton _ _) (π.next_eq_const_of_unique)

/-- With a single arm, the rewards of the rounds are independent under every policy. -/
theorem iIndepFun_reward_envLaw_of_unique (π : Policy ι) :
    iIndepFun (fun t (ω : ℕ → ι × ℝ) ↦ (ω t).2) (envLaw ρ π) :=
  iIndepFun_reward_envLaw_of_const ρ π.next_eq_const_of_unique

/-- With a single arm, the reward of round `t` has the law `ρ t default` of that arm, under every
policy. -/
@[simp]
theorem envLaw_map_reward_of_unique (π : Policy ι) (t : ℕ) :
    (envLaw ρ π).map (fun ω ↦ (ω t).2) = ρ t default := by
  rw [envLaw_map_reward, Measure.eq_dirac_of_subsingleton (Measure.map _ _) default,
    Measure.dirac_bind (Kernel.measurable _)]

end OneArm

end TauCeti.Bandit
