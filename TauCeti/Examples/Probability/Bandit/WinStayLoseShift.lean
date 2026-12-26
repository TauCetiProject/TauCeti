/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Bandit.Deterministic

/-!
# A deterministic two-armed interaction

Two arms `0` and `1` pay the rewards `1` and `0`, surely. The policy plays arm `1` in round `0`,
and in every later round it repeats the arm of the previous round if that arm paid `1` and
switches to the other arm otherwise (win-stay, lose-shift). Its kernel for round `n + 1` reads
the history through round `n` only, so it cannot see the reward of round `n + 1`.

The trajectory is `(1, 0), (0, 1), (0, 1), …`: the law of the interaction is the point mass there,
both for the environment of the deterministic kernel of the rewards and for the stochastic
bandit `(dirac 1, dirac 0)`. In particular the bandit draws the reward of round `t` at the arm of
round `t`: from round `1` on the arm is `0` and the reward `1`. The policy plays the suboptimal arm
`1` once, so its regret after `n ≥ 1` rounds is `1`, the gap of that arm.
-/

public section

noncomputable section

open Finset MeasureTheory Preorder ProbabilityTheory

namespace TauCeti.Examples.WinStayLoseShift

open TauCeti.Bandit

/-- The rewards of the two arms: arm `0` pays `1` and arm `1` pays `0`. -/
def rewards : Fin 2 → ℝ := ![1, 0]

/-- Arm `0` pays `1`. -/
@[simp]
theorem rewards_zero : rewards 0 = 1 := (rfl)

/-- Arm `1` pays `0`. -/
@[simp]
theorem rewards_one : rewards 1 = 0 := (rfl)

/-- The next arm after playing the arm `p.1` with reward `p.2`: the same arm if the reward is `1`,
the other arm otherwise. -/
def nextArm (p : Fin 2 × ℝ) : Fin 2 :=
  if p.2 = 1 then p.1 else p.1 + 1

/-- After the reward `1` the policy stays on the arm. -/
theorem nextArm_of_eq {p : Fin 2 × ℝ} (h : p.2 = 1) : nextArm p = p.1 := ite_eq_left h

/-- After a reward other than `1` the policy switches to the other arm. -/
theorem nextArm_of_ne {p : Fin 2 × ℝ} (h : p.2 ≠ 1) : nextArm p = p.1 + 1 := ite_eq_right h

/-- The choice of the next arm is measurable. -/
theorem measurable_nextArm : Measurable nextArm :=
  Measurable.ite (measurableSet_singleton 1 |>.preimage measurable_snd) measurable_fst
    (measurable_fst.add_const 1)

/-- The win-stay, lose-shift policy: arm `1` in round `0`, then `nextArm` of the arm and reward
of the previous round. -/
def policy : Policy (Fin 2) :=
  Policy.deterministic 1 (fun n h ↦ nextArm (h ⟨n, mem_Iic.2 le_rfl⟩))
    fun _ ↦ measurable_nextArm.comp (measurable_pi_apply _)

/-- The win-stay, lose-shift policy is the deterministic policy that plays arm `1` in round `0`
and `nextArm` of the last arm and reward afterwards. -/
theorem policy_def :
    policy = Policy.deterministic 1 (fun n h ↦ nextArm (h ⟨n, mem_Iic.2 le_rfl⟩))
      (fun _ ↦ measurable_nextArm.comp (measurable_pi_apply _)) := (rfl)

/-- The trajectory `(1, 0), (0, 1), (0, 1), …`. -/
def traj (t : ℕ) : Fin 2 × ℝ :=
  if t = 0 then (1, 0) else (0, 1)

/-- In round `0` the trajectory plays arm `1` and receives `0`. -/
@[simp]
theorem traj_zero : traj 0 = (1, 0) := ite_eq_left rfl

/-- From round `1` on the trajectory plays arm `0` and receives `1`. -/
@[simp]
theorem traj_succ (n : ℕ) : traj (n + 1) = (0, 1) := ite_eq_right n.succ_ne_zero

/-- The win-stay, lose-shift policy against the rewards `rewards` follows `traj`. -/
theorem deterministicTraj_eq_traj :
    deterministicTraj 1 (fun n h ↦ nextArm (h ⟨n, mem_Iic.2 le_rfl⟩)) (fun _ ↦ rewards) = traj := by
  refine (eq_deterministicTraj (by simp) fun n ↦ ?_).symm
  cases n <;> simp [nextArm, frestrictLe_apply]

/-- Against the deterministic kernels of the rewards, the law of the interaction is the point mass
at `traj`. -/
theorem envLaw_eq :
    envLaw (fun _ ↦ Kernel.deterministic rewards .of_discrete) policy = Measure.dirac traj := by
  rw [policy_def, envLaw_deterministic_of_eq_dirac (r := fun _ ↦ rewards)
    fun _ _ ↦ Kernel.deterministic_apply _ _, deterministicTraj_eq_traj]

/-- On the stochastic bandit `(dirac 1, dirac 0)`, the law of the interaction is the point mass at
`traj`. -/
theorem banditLaw_eq :
    banditLaw (fun a ↦ diracProba (rewards a)) policy = Measure.dirac traj := by
  rw [policy_def, banditLaw_diracProba_deterministic, deterministicTraj_eq_traj]

/-- Almost surely, the trajectory is `(1, 0), (0, 1), (0, 1), …`. -/
theorem ae_eq_traj : ∀ᵐ ω ∂banditLaw (fun a ↦ diracProba (rewards a)) policy, ω = traj := by
  rw [banditLaw_eq, ae_dirac_eq]
  exact Filter.eventually_pure.2 rfl

/-- After `n + 1` rounds the suboptimal arm `1` has been played once, in round `0`. -/
theorem pullCount_one_traj (n : ℕ) : pullCount 1 (n + 1) traj = 1 := by
  induction n with
  | zero => simp [pullCount_succ]
  | succ n ih =>
    rw [pullCount_succ, ih]
    simp

/-- The regret of the win-stay, lose-shift policy on `(dirac 1, dirac 0)` after `n + 1` rounds is
`1`. -/
theorem regret_eq_one (n : ℕ) :
    regret (fun a ↦ diracProba (rewards a)) policy (n + 1) = 1 := by
  have hsup : univ.sup' univ_nonempty rewards = 1 :=
    le_antisymm (sup'_le _ _ fun a _ ↦ by fin_cases a <;> simp)
      (le_sup'_of_le _ (mem_univ 0) (by simp))
  have hsum : ∑ t ∈ range (n + 1), (traj t).2 = n := by
    rw [sum_range_succ']
    simp
  rw [policy_def, regret_diracProba_deterministic, deterministicTraj_eq_traj, hsup, hsum]
  push_cast
  ring

end TauCeti.Examples.WinStayLoseShift
