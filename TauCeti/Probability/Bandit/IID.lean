/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Bandit.Stochastic
public import Mathlib.Probability.UniformOn
import TauCeti.Probability.UniformSampling
import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Policies that ignore the history

The policy `TauCeti.Bandit.Policy.iid μ` draws the arm of every round from the same law `μ`,
whatever the history. Against any environment the arms of the rounds then all have law `μ`
(`TauCeti.Bandit.map_arm_envLaw_iid`), so the expected pull count of an arm `a` before round `n`
is `n * μ {a}`, and on a stochastic bandit with finite means the expected reward of every round is
the `μ`-average of the means and the regret after `n` rounds is `n` times the `μ`-average of the
gaps.

For finitely many arms the uniform law `ProbabilityTheory.uniformOn Set.univ` gives the policy
that plays every arm with probability `1 / K`, `K` the number of arms. Its regret after `n` rounds
is `n / K` times the sum of the gaps: it grows linearly in `n` unless all arms are optimal, which
is the baseline that the regret bounds of adaptive policies improve on. For the two-armed bandit
`(dirac 1, dirac 0)` the regret is `n / 2`.

## Main definitions

* `TauCeti.Bandit.Policy.iid μ`: the policy that draws every arm from `μ`, whatever the history.

## Main statements

* `TauCeti.Bandit.map_arm_envLaw_iid`: under `Policy.iid μ`, the arm of every round has law `μ`.
* `TauCeti.Bandit.integral_pullCount_envLaw_iid`: the expected pull count of `a` before round `n`
  is `n * μ.real {a}`.
* `TauCeti.Bandit.integral_reward_banditLaw_iid`, `TauCeti.Bandit.regret_iid`: the expected reward
  of every round is `∑ a, μ.real {a} * mean ν a`, and the regret after `n` rounds is
  `n * ∑ a, μ.real {a} * gap ν a`.
* `TauCeti.Bandit.regret_iid_uniformOn`: the regret of the uniform policy is
  `n / K * ∑ a, gap ν a`.

## References

* T. Lattimore and C. Szepesvári, *Bandit Algorithms* (2020), Definition 4.7 for policies and
  Lemma 4.5 for the regret decomposition used here.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability

namespace TauCeti.Bandit

variable {ι : Type*} [MeasurableSpace ι]

namespace Policy

/-- The policy that draws the arm of every round from the probability measure `μ`, independently
of the history. -/
def iid (μ : Measure ι) [IsProbabilityMeasure μ] : Policy ι where
  first := μ
  next _ := Kernel.const _ μ
  isProbabilityMeasure_first := inferInstance
  isMarkovKernel_next _ := inferInstance

variable {μ : Measure ι} [IsProbabilityMeasure μ]

/-- The arm of round `0` of `Policy.iid μ` has law `μ`. -/
@[simp]
theorem iid_first : (iid μ).first = μ := (rfl)

/-- The kernel of round `n + 1` of `Policy.iid μ` is the constant kernel of `μ`. -/
@[simp]
theorem iid_next (n : ℕ) : (iid μ).next n = Kernel.const _ μ := (rfl)

end Policy

variable (ρ : ℕ → Kernel ι ℝ) [∀ t, IsMarkovKernel (ρ t)] (μ : Measure ι) [IsProbabilityMeasure μ]

/-- Under the policy `Policy.iid μ`, the arm of every round has law `μ`, whatever the
environment. -/
@[simp]
theorem map_arm_envLaw_iid (t : ℕ) :
    (envLaw ρ (Policy.iid μ)).map (fun ω ↦ (ω t).1) = μ := by
  cases t with
  | zero => rw [envLaw_map_arm_zero, Policy.iid_first]
  | succ n =>
    have h := congrArg Measure.snd (envLaw_map_history_arm_succ ρ (Policy.iid μ) n)
    rwa [Measure.snd_map_prodMk (Preorder.measurable_frestrictLe n) (by fun_prop),
      Policy.iid_next, Measure.compProd_const, Measure.snd_prod] at h

/-- Under the policy `Policy.iid μ`, the arm of round `t` lies in a measurable set `s` with
probability `μ s`. -/
theorem measure_preimage_arm_envLaw_iid (t : ℕ) {s : Set ι} (hs : MeasurableSet s) :
    envLaw ρ (Policy.iid μ) ((fun ω ↦ (ω t).1) ⁻¹' s) = μ s := by
  rw [← Measure.map_apply (by fun_prop) hs, map_arm_envLaw_iid]

section Count

variable [MeasurableSingletonClass ι]

/-- Under the policy `Policy.iid μ`, round `t` plays the arm `a` with probability `μ {a}`. -/
@[simp]
theorem measureReal_preimage_arm_envLaw_iid (t : ℕ) (a : ι) :
    (envLaw ρ (Policy.iid μ)).real ((fun ω ↦ (ω t).1) ⁻¹' {a}) = μ.real {a} := by
  rw [measureReal_def, measure_preimage_arm_envLaw_iid ρ μ t (measurableSet_singleton a),
    measureReal_def]

/-- Under the policy `Policy.iid μ`, the expected number of plays of the arm `a` in the rounds
before `n` is `n * μ {a}`. -/
theorem integral_pullCount_envLaw_iid [DecidableEq ι] (a : ι) (n : ℕ) :
    ∫ ω, (pullCount a n ω : ℝ) ∂envLaw ρ (Policy.iid μ) = n * μ.real {a} := by
  simp_rw [Measure.integral_pullCount, measureReal_preimage_arm_envLaw_iid, sum_const, card_range,
    nsmul_eq_mul]

end Count

section Bandit

variable [MeasurableSingletonClass ι] [Fintype ι] {ν : ι → ProbabilityMeasure ℝ} {μ}

/-- If every arm has a finite mean, the expected reward of every round under the policy
`Policy.iid μ` is the `μ`-average of the means. -/
theorem integral_reward_banditLaw_iid (hν : ∀ a, Integrable (fun x ↦ x) (ν a : Measure ℝ))
    (t : ℕ) : ∫ ω, (ω t).2 ∂banditLaw ν (Policy.iid μ) = ∑ a, μ.real {a} * mean ν a := by
  rw [banditLaw_def, integral_arm_reward _ _ (t := t) (F := fun _ x ↦ x)
    fun a ↦ by simpa only [rewardKernel_apply] using hν a]
  simp_rw [measureReal_preimage_arm_envLaw_iid, rewardKernel_apply, smul_eq_mul, mean_def]

variable [Nonempty ι]

/-- If every arm has a finite mean, the regret of the policy `Policy.iid μ` after `n` rounds is `n`
times the `μ`-average of the gaps. -/
theorem regret_iid (hν : ∀ a, Integrable (fun x ↦ x) (ν a : Measure ℝ)) (n : ℕ) :
    regret ν (Policy.iid μ) n = n * ∑ a, μ.real {a} * gap ν a := by
  simp_rw [regret_eq_sum_integral_gap _ hν, integral_gap_arm, banditLaw_def,
    measureReal_preimage_arm_envLaw_iid, sum_const, card_range, nsmul_eq_mul]

end Bandit

/-! ### The uniform policy -/

section Uniform

variable [MeasurableSingletonClass ι] [Fintype ι]

/-- Under the uniform policy, round `t` plays the arm `a` with probability `1 / K`, `K` the number
of arms. -/
theorem measureReal_preimage_arm_envLaw_iid_uniformOn [Nonempty ι] (t : ℕ) (a : ι) :
    (envLaw ρ (Policy.iid (uniformOn Set.univ))).real ((fun ω ↦ (ω t).1) ⁻¹' {a}) =
      (Fintype.card ι : ℝ)⁻¹ := by
  rw [measureReal_preimage_arm_envLaw_iid, uniformOn_univ_real_singleton]

/-- Under the uniform policy, the expected number of plays of the arm `a` in the rounds before `n`
is `n / K`, `K` the number of arms. -/
theorem integral_pullCount_envLaw_iid_uniformOn [DecidableEq ι] [Nonempty ι] (a : ι) (n : ℕ) :
    ∫ ω, (pullCount a n ω : ℝ) ∂envLaw ρ (Policy.iid (uniformOn Set.univ)) =
      n / Fintype.card ι := by
  rw [integral_pullCount_envLaw_iid, uniformOn_univ_real_singleton, div_eq_mul_inv]

variable [Nonempty ι] {ν : ι → ProbabilityMeasure ℝ}

/-- If every arm has a finite mean, the expected reward of every round under the uniform policy is
the average of the means. -/
theorem integral_reward_banditLaw_iid_uniformOn
    (hν : ∀ a, Integrable (fun x ↦ x) (ν a : Measure ℝ)) (t : ℕ) :
    ∫ ω, (ω t).2 ∂banditLaw ν (Policy.iid (uniformOn Set.univ)) =
      (∑ a, mean ν a) / Fintype.card ι := by
  simp_rw [integral_reward_banditLaw_iid hν, uniformOn_univ_real_singleton, ← mul_sum,
    inv_mul_eq_div]

/-- If every arm has a finite mean, the regret of the uniform policy after `n` rounds is `n / K`
times the sum of the gaps, `K` the number of arms. -/
theorem regret_iid_uniformOn (hν : ∀ a, Integrable (fun x ↦ x) (ν a : Measure ℝ)) (n : ℕ) :
    regret ν (Policy.iid (uniformOn Set.univ)) n = n / Fintype.card ι * ∑ a, gap ν a := by
  simp_rw [regret_iid hν, uniformOn_univ_real_singleton, ← mul_sum, ← mul_assoc,
    div_eq_mul_inv]

end Uniform

/-! ### A two-armed example -/

section TwoArmed

/-- The two-armed bandit whose arm `0` always pays `1` and whose arm `1` always pays `0`. -/
private abbrev twoArmed : Fin 2 → ProbabilityMeasure ℝ := ![diracProba 1, diracProba 0]

private theorem integrable_twoArmed (a : Fin 2) :
    Integrable (fun x ↦ x) (twoArmed a : Measure ℝ) := by
  fin_cases a <;>
  · simp only [twoArmed, diracProba]
    exact integrable_dirac eNorm_lt_top

private theorem mean_twoArmed : mean twoArmed = ![1, 0] := by
  ext a
  fin_cases a <;> simp [twoArmed, mean_def, diracProba]

/-- Under the uniform policy on `(dirac 1, dirac 0)`, the expected reward of every round is
`1 / 2`. -/
example (t : ℕ) :
    ∫ ω, (ω t).2 ∂banditLaw twoArmed (Policy.iid (uniformOn Set.univ)) = 1 / 2 := by
  rw [integral_reward_banditLaw_iid_uniformOn integrable_twoArmed, mean_twoArmed]
  simp

/-- Under the uniform policy on `(dirac 1, dirac 0)`, the regret after `n` rounds is `n / 2`: the
gaps are `(0, 1)`. -/
example (n : ℕ) : regret twoArmed (Policy.iid (uniformOn Set.univ)) n = n / 2 := by
  have h0 : gap twoArmed 0 = 0 := (gap_eq_zero_iff _ _).2 fun b ↦ by
    fin_cases b <;> simp [mean_twoArmed]
  have h1 : gap twoArmed 1 = 1 := by
    rw [gap_def, mean_twoArmed]
    simp [Fin.univ_succ]
  rw [regret_iid_uniformOn integrable_twoArmed, Fin.sum_univ_two, h0, h1]
  simp

end TwoArmed

end TauCeti.Bandit
