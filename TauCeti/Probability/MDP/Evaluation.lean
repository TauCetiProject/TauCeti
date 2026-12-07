/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MDP.FiniteHorizon
public import TauCeti.Probability.MDP.Optimality
public import TauCeti.Probability.MDP.StationaryKernel
public import TauCeti.Probability.MarkovChain.StateAction
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Expected returns of stationary policies and optimality among all policies

The value `V^π = M.value γ π` of a randomized stationary policy `π` is defined analytically, as
the fixed point of the Bellman evaluation operator `T^π = M.bellmanEval γ π`, while its expected
discounted return `M.expectedReturn γ (ofStationary π) s` is an integral against the trajectory
law built by the Ionescu–Tulcea construction. This file identifies the two, and describes the
trajectory law of a stationary policy as a Markov chain.

Under a Markov policy `ofMarkov π` the action at time `n` is drawn from `π n` at the state at
time `n`, so the expected value of a function of the pair at time `n` is the expected value of
its `π n`-average over the actions (`HistoryPolicy.integral_comp_eval_ofMarkov`). Hence the Bellman
residuals of a sequence of value functions related by the evaluation operators integrate to zero,
and the residual decomposition of the `N`-step return gives `T^π` as the one-step operator of
policy evaluation: the `N`-step return of `ofStationary π` with terminal value `g` is
`(T^π)^N g` (`MDP.finiteReturn_ofStationary_eq_iterate_bellmanEval`), for every discount. For
`γ < 1` the `N`-step returns with terminal value `0` converge to the expected discounted return
and the iterates `(T^π)^N 0` converge to `V^π`, so the two agree.

The same limit applied to backward induction shows that, for `γ < 1`, no history-dependent
randomized policy has an expected discounted return above the optimal value
`V⋆ = M.optimalValue γ`, since the `N`-step returns are at most `T^N 0`, which converges to
`V⋆`. A deterministic stationary policy greedy for `V⋆` has value `V⋆`, hence expected return
`V⋆`, so `V⋆ s` is the largest expected return from `s`.

Under a stationary policy, the joint steps of the trajectory law do not depend on the past
before the last pair: the trajectory is the Markov chain on state-action pairs that draws the
next state from the transition kernel and then the next action from `π` at that state
(`HistoryPolicy.trajLaw_ofStationary`). Its states alone form the Markov chain of the state
kernel `M.stationaryKernel π` (`MDP.trajLaw_ofStationary_map_state`).

## Main results

* `MDP.finiteReturn_ofMarkov_eq_of_bellmanEval_eq`: finite-horizon policy evaluation for a
  randomized Markov policy.
* `MDP.finiteReturn_ofStationary_eq_iterate_bellmanEval`: the `N`-step return of a stationary
  policy is `(T^π)^N g`.
* `MDP.expectedReturn_eq_value`: for `γ < 1` the expected discounted return of a stationary
  policy is its value.
* `HistoryPolicy.trajLaw_ofStationary`, `MDP.trajLaw_ofStationary_map_state`: the trajectory law
  of a stationary policy is a Markov chain on state-action pairs, and its state process is the
  Markov chain of the state kernel.
* `MDP.expectedReturn_le_optimalValue`: for `γ < 1` every history-dependent randomized policy
  has expected discounted return at most `V⋆`.
* `MDP.isGreatest_expectedReturn`, `MDP.iSup_expectedReturn`: for `γ < 1`, `V⋆ s` is the largest
  expected discounted return from `s`, attained by a deterministic stationary policy.

## References

* M. L. Puterman, *Markov decision processes: discrete stochastic dynamic programming*, Wiley,
  1994, Theorem 6.1.1 and Section 6.2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology TauCeti.Probability
open scoped NNReal ENNReal

namespace TauCeti

namespace HistoryPolicy

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Countable S]
  [MeasurableSingletonClass S] (κ : Kernel (S × A) S) [IsMarkovKernel κ] (π : S → PMF A)

/-- Under a stationary policy, the joint step from a history applies to its last pair the
kernel that draws the next state from `κ` and then the next action from `π` at that state. -/
theorem step_ofStationary (n : ℕ) :
    (ofStationary π).step κ n =
      chainStep (fun _ ↦ κ ⊗ₖ (Kernel.ofPMF π).comap Prod.snd measurable_snd) n := by
  ext h t ht
  rw [step_def, chainStep_def, Kernel.comap_compProd, Kernel.compProd_apply ht,
    Kernel.compProd_apply ht]
  simp [Kernel.comap_apply, ofStationary_next]

/-- **The trajectory law of a stationary policy** is the law of the Markov chain on state-action
pairs started from `dirac s ⊗ₘ π` that draws the next state from `κ` and then the next action
from `π` at that state. -/
theorem trajLaw_ofStationary (s : S) :
    (ofStationary π).trajLaw κ s =
      markovChainLaw (Measure.dirac s ⊗ₘ Kernel.ofPMF π)
        (κ ⊗ₖ (Kernel.ofPMF π).comap Prod.snd measurable_snd) := by
  rw [trajLaw_def, Measure.markovChainLaw_eq_trajMeasure, ofStationary_first]
  congr 1
  exact funext (step_ofStationary κ π)

/-- Under the Markov policy `ofMarkov π`, the expected value of a bounded function of the pair at
time `n` is the expected value of its average over the actions drawn from `π n` at the state at
time `n`. -/
theorem integral_comp_eval_ofMarkov [Fintype A] [MeasurableSingletonClass A]
    (π : ℕ → S → PMF A) (s : S) (n : ℕ) {f : S × A → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C) :
    ∫ ω, f (ω n) ∂((ofMarkov π).trajLaw κ s) =
      ∫ ω, ∑ a, (π n (ω n).1 a).toReal * f ((ω n).1, a) ∂((ofMarkov π).trajLaw κ s) := by
  set μ := (ofMarkov π).trajLaw κ s
  have hint : Integrable f (μ.map (fun x ↦ (x n).1) ⊗ₘ Kernel.ofPMF (π n)) :=
    Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable C
      (Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hf x))
  rw [← integral_map (measurable_pi_apply n).aemeasurable
      (measurable_of_countable f).aestronglyMeasurable,
    trajLaw_ofMarkov_map_eval, Measure.integral_compProd hint,
    integral_map (measurable_pi_apply n).fst.aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  simp only [Kernel.ofPMF_apply, PMF.integral_eq_sum, smul_eq_mul]

end HistoryPolicy

namespace MDP

open HistoryPolicy

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Countable S]
  [MeasurableSingletonClass S] [MeasurableSingletonClass A] (M : MDP S A)

/-! ### The state process of a stationary policy -/

section StateProcess

variable [Countable A]

/-- Drawing an action from `π s` and then the next state from the transition kernel gives the
state kernel of `π`. -/
theorem snd_ofPMF_compProd_transKernel (π : S → PMF A) :
    (Kernel.ofPMF π ⊗ₖ M.transKernel).snd = M.stationaryKernel π := by
  ext s t ht
  rw [Kernel.snd_apply' _ _ ht, Kernel.compProd_apply (measurable_snd ht), stationaryKernel_apply,
    PMF.toMeasure_bind, Measure.bind_apply ht (Kernel.aemeasurable _), Kernel.ofPMF_apply]
  simp [transKernel_apply, Kernel.ofPMF_apply, Set.preimage_preimage]

/-- **The state process of a stationary policy** `π` is the Markov chain of the state kernel of
`π` started at the initial state. -/
theorem trajLaw_ofStationary_map_state (π : S → PMF A) (s : S) :
    ((ofStationary π).trajLaw M.transKernel s).map (fun x n ↦ (x n).1) =
      markovChainLaw (Measure.dirac s) (M.stationaryKernel π) := by
  rw [trajLaw_ofStationary, Measure.markovChainLaw_compProd_map_fst]
  simp_rw [snd_ofPMF_compProd_transKernel]

end StateProcess

/-! ### Policy evaluation -/

section Evaluation

variable [Fintype A]

/-- **Finite-horizon policy evaluation.** Let `π` be a randomized Markov policy and `v` a
sequence of bounded value functions with `v n = T^(π n) (v (n + 1))` for every `n < N`, where
`T^(π n) = M.bellmanEval γ (π n)`. Then the `N`-step return of `ofMarkov π` with terminal value
`v N` is `v 0`, for every discount `γ`. -/
theorem finiteReturn_ofMarkov_eq_of_bellmanEval_eq (γ : ℝ≥0) {N : ℕ} {π : ℕ → S → PMF A}
    {v : ℕ → BoundedFn S} (hv : ∀ n < N, M.bellmanEval γ (π n) (v (n + 1)) = v n) (s : S) :
    M.finiteReturn γ N (v N) (ofMarkov π) s = v 0 s := by
  rw [M.finiteReturn_eq_add_sum_integral γ N v, add_eq_left]
  refine sum_eq_zero fun n hn ↦ mul_eq_zero_of_right _ ?_
  have hf (x : S × A) : |M.reward x.1 x.2 + γ * M.expect (v (n + 1)) x.1 x.2 - v n x.1| ≤
      M.rewardBound + γ * ‖v (n + 1)‖ + ‖v n‖ := by
    refine (abs_sub _ _).trans (add_le_add (M.abs_reward_add_expect_le γ _ _ _) ?_)
    exact (Real.norm_eq_abs _).symm.trans_le (lp.norm_apply_le_norm ENNReal.top_ne_zero _ _)
  rw [integral_comp_eval_ofMarkov M.transKernel π s n
    (f := fun x ↦ M.reward x.1 x.2 + γ * M.expect (v (n + 1)) x.1 x.2 - v n x.1) hf]
  -- Averaged over the actions, the residual is `T^(π n) (v (n + 1)) - v n = 0`.
  refine integral_eq_zero_of_ae (Eventually.of_forall fun ω ↦ ?_)
  have h := congrArg (· (ω n).1) (hv n (mem_range.1 hn))
  simp only [bellmanEval_apply] at h
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, (π n (ω n).1).sum_toReal_eq_one, one_mul, h,
    sub_self, Pi.zero_apply]

/-- **Finite-horizon evaluation of a stationary policy.** For every discount `γ` and bounded
terminal value `g`, the `N`-step return of `ofStationary π` with terminal value `g` is
`(T^π)^N g`, where `T^π = M.bellmanEval γ π`. -/
theorem finiteReturn_ofStationary_eq_iterate_bellmanEval (γ : ℝ≥0) (N : ℕ) (g : BoundedFn S)
    (π : S → PMF A) (s : S) :
    M.finiteReturn γ N g (ofStationary π) s = (M.bellmanEval γ π)^[N] g s := by
  have h := M.finiteReturn_ofMarkov_eq_of_bellmanEval_eq γ (N := N) (π := fun _ ↦ π)
    (v := fun n ↦ (M.bellmanEval γ π)^[N - n] g) (fun n hn ↦ by
      rw [← Function.iterate_succ_apply' (M.bellmanEval γ π),
        show (N - (n + 1)).succ = N - n by omega]) s
  simpa [← ofStationary_eq_ofMarkov] using h

/-- **The value of a stationary policy is its expected return.** For `γ < 1`, the expected
discounted return of `ofStationary π` from `s` is the value `V^π s`, the fixed point of the
evaluation operator `M.bellmanEval γ π`. -/
theorem expectedReturn_eq_value {γ : ℝ≥0} (hγ : γ < 1) (π : S → PMF A) (s : S) :
    M.expectedReturn γ (ofStationary π) s = M.value γ π s := by
  refine tendsto_nhds_unique (M.tendsto_finiteReturn (ofStationary π) s hγ) ?_
  have h (N : ℕ) : M.finiteReturn γ N 0 (ofStationary π) s = (M.bellmanEval γ π)^[N] 0 s := by
    rw [← M.finiteReturn_ofStationary_eq_iterate_bellmanEval γ N 0 π s, lp.coeFn_zero]
  simp only [h]
  exact (((continuous_apply s).comp lp.uniformContinuous_coe.continuous).tendsto _).comp
    (M.tendsto_iterate_bellmanEval hγ π 0)

end Evaluation

/-! ### Optimality among history-dependent policies -/

section Optimality

variable [Finite A] [Nonempty A]

/-- **The optimal value dominates every policy.** For `γ < 1`, no history-dependent randomized
policy has an expected discounted return above the optimal value `V⋆ = M.optimalValue γ`. -/
theorem expectedReturn_le_optimalValue {γ : ℝ≥0} (hγ : γ < 1) (π : HistoryPolicy S A) (s : S) :
    M.expectedReturn γ π s ≤ M.optimalValue γ s := by
  have h (N : ℕ) : M.finiteReturn γ N 0 π s ≤ (M.bellman γ)^[N] 0 s := by
    simpa only [lp.coeFn_zero] using M.finiteReturn_le_iterate_bellman γ N 0 π s
  exact le_of_tendsto_of_tendsto' (M.tendsto_finiteReturn π s hγ)
    ((((continuous_apply s).comp lp.uniformContinuous_coe.continuous).tendsto _).comp
      (M.tendsto_iterate_bellman hγ 0)) h

/-- **The optimal value is the largest expected return.** For `γ < 1` and every state `s`,
`V⋆ s` is the largest expected discounted return from `s` of a history-dependent randomized
policy. It is attained by `ofStationary (ofDet d)` for every deterministic stationary policy `d`
greedy for `V⋆`, and such a `d` exists. -/
theorem isGreatest_expectedReturn {γ : ℝ≥0} (hγ : γ < 1) (s : S) :
    IsGreatest (Set.range fun π : HistoryPolicy S A ↦ M.expectedReturn γ π s)
      (M.optimalValue γ s) := by
  have := Fintype.ofFinite A
  obtain ⟨d, hd⟩ := M.exists_value_ofDet_eq_optimalValue hγ
  exact ⟨⟨ofStationary (ofDet d), (M.expectedReturn_eq_value hγ _ s).trans (by rw [hd])⟩,
    Set.forall_mem_range.2 fun π ↦ M.expectedReturn_le_optimalValue hγ π s⟩

/-- For `γ < 1` the optimal value at `s` is the supremum of the expected discounted returns from
`s` of history-dependent randomized policies. -/
theorem iSup_expectedReturn {γ : ℝ≥0} (hγ : γ < 1) (s : S) :
    ⨆ π : HistoryPolicy S A, M.expectedReturn γ π s = M.optimalValue γ s := by
  rw [← sSup_range]
  exact (M.isGreatest_expectedReturn hγ s).csSup_eq

end Optimality

end MDP

end TauCeti
