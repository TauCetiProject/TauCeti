/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Bandit.Stochastic
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Dirac

/-!
# Deterministic policies in deterministic environments

When the policy chooses every arm as a function of the history and the environment pays a reward
that is a function of the round and the arm, nothing in the interaction is random: there is one
trajectory, and its law is the point mass there.

## Main definitions

* `TauCeti.Bandit.deterministicTraj a₀ f r`: the trajectory of the deterministic policy that plays
  `a₀` in round `0` and `f n` of the history through round `n` in round `n + 1`, when the reward
  of the arm `a` in round `t` is `r t a`.

## Main statements

* `TauCeti.Bandit.eq_deterministicTraj`: `deterministicTraj a₀ f r` is the only trajectory whose
  rounds follow these rules.
* `TauCeti.Bandit.envLaw_deterministic`: the law of the interaction of the deterministic policy
  `TauCeti.Bandit.Policy.deterministic a₀ f hf` with the environment of the deterministic kernels
  of `r t` is the point mass at `deterministicTraj a₀ f r`.
* `TauCeti.Bandit.banditLaw_deterministic`, `TauCeti.Bandit.regret_deterministic`: the same for the
  stochastic bandit of point masses at `y : ι → ℝ`, whose regret after `n` rounds is then
  `n * max_a y a` minus the sum of the rewards of the first `n` rounds of the trajectory.

## References

* T. Lattimore and C. Szepesvári, *Bandit Algorithms* (2020), Definition 4.7 for policies and
  Sections 4.6–4.7 for the law of the interaction.
-/

public section

noncomputable section

open Finset MeasureTheory Preorder ProbabilityTheory

namespace TauCeti.Bandit

variable {ι : Type*}

section Traj

variable (a₀ : ι) (f : (n : ℕ) → ((_ : Iic n) → ι × ℝ) → ι) (r : ℕ → ι → ℝ)

/-- The trajectory of the deterministic policy that plays `a₀` in round `0` and `f n` of the
history through round `n` in round `n + 1`, when the reward of the arm `a` in round `t` is
`r t a`. -/
def deterministicTraj : ℕ → ι × ℝ
  | 0 => (a₀, r 0 a₀)
  | n + 1 => (f n fun i ↦ deterministicTraj i, r (n + 1) (f n fun i ↦ deterministicTraj i))
termination_by n => n
decreasing_by all_goals exact Nat.lt_succ_of_le (mem_Iic.1 i.property)

/-- In round `0` the trajectory plays `a₀` and receives its reward. -/
@[simp]
theorem deterministicTraj_zero : deterministicTraj a₀ f r 0 = (a₀, r 0 a₀) := by
  rw [deterministicTraj]

/-- In round `n + 1` the trajectory plays the arm chosen by `f n` from its history through round
`n` and receives its reward. -/
theorem deterministicTraj_succ (n : ℕ) :
    deterministicTraj a₀ f r (n + 1) =
      (f n (frestrictLe n (deterministicTraj a₀ f r)),
        r (n + 1) (f n (frestrictLe n (deterministicTraj a₀ f r)))) := by
  rw [deterministicTraj]
  -- `frestrictLe n ω` is `fun i ↦ ω i` by definition.
  rfl

/-- In every round the trajectory receives the reward `r t` of the arm it plays. -/
@[simp]
theorem deterministicTraj_snd (t : ℕ) :
    (deterministicTraj a₀ f r t).2 = r t (deterministicTraj a₀ f r t).1 := by
  cases t with
  | zero => simp
  | succ n => simp [deterministicTraj_succ]

variable {a₀ f r}

/-- `deterministicTraj a₀ f r` is the only trajectory that plays `a₀` in round `0` and
`f n` of its history through round `n` in round `n + 1`, and whose reward in each round `t` is
`r t` at the arm played. -/
theorem eq_deterministicTraj {ω : ℕ → ι × ℝ} (h₀ : ω 0 = (a₀, r 0 a₀))
    (hsucc : ∀ n, ω (n + 1) = (f n (frestrictLe n ω), r (n + 1) (f n (frestrictLe n ω)))) :
    ω = deterministicTraj a₀ f r := by
  funext t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    cases t with
    | zero => rw [h₀, deterministicTraj_zero]
    | succ n =>
      have h : frestrictLe n ω = frestrictLe n (deterministicTraj a₀ f r) :=
        funext fun i ↦ ih i (Nat.lt_succ_of_le (mem_Iic.1 i.property))
      rw [hsucc, deterministicTraj_succ, h]

end Traj

section Law

variable [MeasurableSpace ι] {a₀ : ι} {f : (n : ℕ) → ((_ : Iic n) → ι × ℝ) → ι}
  {hf : ∀ n, Measurable (f n)} {ρ : ℕ → Kernel ι ℝ} [∀ t, IsMarkovKernel (ρ t)] {r : ℕ → ι → ℝ}

/-- **The interaction of a deterministic policy with a deterministic environment.** If the policy
plays `a₀` in round `0` and `f n` of the history through round `n` in round `n + 1`, and the
reward of the arm `a` in round `t` is surely `r t a`, then the law of the interaction is the point
mass at the trajectory `deterministicTraj a₀ f r`. -/
theorem envLaw_deterministic (hρ : ∀ t a, ρ t a = Measure.dirac (r t a)) :
    envLaw ρ (Policy.deterministic a₀ f hf) = Measure.dirac (deterministicTraj a₀ f r) := by
  refine (eq_envLaw _ _ ?_ fun n ↦ ?_).symm
  · rw [Measure.map_dirac' (measurable_pi_apply 0), Policy.deterministic_first,
      Measure.dirac_compProd, hρ, Measure.map_dirac' measurable_prodMk_left,
      deterministicTraj_zero]
  · -- The joint step at the history `h` is the point mass at the next arm and its reward.
    have hstep (h : (_ : Iic n) → ι × ℝ) :
        envStep ρ (Policy.deterministic a₀ f hf) n h =
          Measure.dirac (f n h, r (n + 1) (f n h)) := by
      ext s hs
      rw [envStep_def, Kernel.compProd_apply hs, Policy.deterministic_next,
        Kernel.deterministic_apply,
        lintegral_dirac' _ (Kernel.measurable_kernel_prodMk_left' hs h),
        Kernel.prodMkLeft_apply, hρ, Measure.dirac_apply' _ (measurable_prodMk_left hs),
        Measure.dirac_apply' _ hs]
      -- The constant `1` composed with `Prod.mk` is `1` by definition (`Pi.one_comp`).
      exact (Set.indicator_comp_right _ (g := 1)).symm
    rw [Measure.map_dirac' ((measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))),
      Measure.map_dirac' (measurable_frestrictLe n), Measure.dirac_compProd, hstep,
      Measure.map_dirac' measurable_prodMk_left, deterministicTraj_succ]

end Law

section Bandit

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] {a₀ : ι}
  {f : (n : ℕ) → ((_ : Iic n) → ι × ℝ) → ι} {hf : ∀ n, Measurable (f n)} (y : ι → ℝ)

/-- The law of the deterministic policy `Policy.deterministic a₀ f hf` on the stochastic bandit of
point masses at `y` is the point mass at the trajectory whose reward of the arm `a` is always
`y a`. -/
theorem banditLaw_deterministic [Countable ι] :
    banditLaw (fun a ↦ diracProba (y a)) (Policy.deterministic a₀ f hf) =
      Measure.dirac (deterministicTraj a₀ f fun _ ↦ y) := by
  rw [banditLaw_def]
  exact envLaw_deterministic fun _ a ↦ by rw [rewardKernel_apply, diracProba_toMeasure]

/-- The regret after `n` rounds of the deterministic policy `Policy.deterministic a₀ f hf` on the
stochastic bandit of point masses at `y` is `n * max_a y a` minus the sum of the rewards of the
first `n` rounds of its trajectory. -/
theorem regret_deterministic [Fintype ι] [Nonempty ι] (n : ℕ) :
    regret (fun a ↦ diracProba (y a)) (Policy.deterministic a₀ f hf) n =
      n * univ.sup' univ_nonempty y - ∑ t ∈ range n, (deterministicTraj a₀ f (fun _ ↦ y) t).2 := by
  have hmean : mean (fun a ↦ diracProba (y a)) = y := by
    funext a
    rw [mean_def, diracProba_toMeasure, integral_dirac]
  have hm : Measurable fun ω : ℕ → ι × ℝ ↦ ∑ t ∈ range n, (ω t).2 := by fun_prop
  rw [regret_def, hmean, banditLaw_deterministic, integral_dirac' _ _ hm.stronglyMeasurable]

end Bandit

end TauCeti.Bandit
