/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MDP.Optimality

/-!
# Value iteration for a discounted Markov decision process

**Value iteration** computes the optimal value `V⋆ = M.optimalValue γ` of a discounted MDP as the
limit of the iterates `v_k = T^k v₀` of the Bellman optimality operator `T = M.bellman γ`, from
any bounded starting function `v₀`. For `γ < 1` this file gives the rate of this convergence, the
loss of a policy that is greedy for an approximation of `V⋆`, and, on a finite state space, the
eventual optimality of the greedy policies of value iteration.

Since `T` is a `γ`-contraction with fixed point `V⋆`, the iterates satisfy
`‖v_k - V⋆‖ ≤ γ^k ‖v₀ - V⋆‖` and `‖v_k - V⋆‖ ≤ ‖v₀ - T v₀‖ γ^k / (1 - γ)`, and one step of
value iteration is within `γ / (1 - γ) ‖T v - v‖` of `V⋆`: the last bound is computable from two
consecutive iterates and serves as a stopping criterion.

A deterministic policy `π` greedy for a bounded `v` has an evaluation operator `T^π` agreeing with
`T` at `v`, and comparing `T^π V^π` with `T V⋆` through `v` gives
`‖V^π - V⋆‖ ≤ 2γ / (1 - γ) ‖v - V⋆‖`.

On a finite state space the greedy actions vary upper semicontinuously: every policy greedy for a
function close enough to `w` is greedy for `w`, since a strict inequality between two one-step
values at `w` persists near `w` and there are finitely many states and pairs of actions. Applied
at `w = V⋆`, every policy greedy for `v_k` is optimal once `k` is large enough. A finite state
space is needed here: with infinitely many states the gaps between optimal and suboptimal one-step
values may accumulate at `0`, and no iterate need have an optimal greedy policy.

## Main results

* `MDP.norm_iterate_bellman_sub_optimalValue_le`: `‖v_k - V⋆‖ ≤ γ^k ‖v₀ - V⋆‖`;
  `MDP.apriori_norm_iterate_bellman_sub_optimalValue_le`: `‖v_k - V⋆‖ ≤ ‖v₀ - T v₀‖ γ^k / (1 - γ)`;
  `MDP.norm_bellman_sub_optimalValue_le`: `‖T v - V⋆‖ ≤ γ / (1 - γ) ‖T v - v‖`.
* `MDP.norm_value_ofDet_sub_optimalValue_le_of_isGreedy`: a deterministic policy greedy for `v`
  has value within `2γ / (1 - γ) ‖v - V⋆‖` of `V⋆`.
* `MDP.eventually_isGreedy_imp_isGreedy`: on a finite state space, a policy greedy for every `v`
  near enough to `w` is greedy for `w`.
* `MDP.eventually_isGreedy_iterate_bellman_imp_value_ofDet_eq_optimalValue`: on a finite state
  space, every policy greedy for `v_k` is optimal for all large `k`.

## References

* M. L. Puterman, *Markov decision processes: discrete stochastic dynamic programming*, Wiley,
  1994, Theorem 6.3.1.
* S. P. Singh and R. C. Yee, *An upper bound on the loss from approximate optimal-value
  functions*, Mach. Learn. **16** (1994), 227–233.
-/

public section

noncomputable section

open Filter Topology
open scoped NNReal

namespace TauCeti.MDP

variable {S A : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  (M : MDP S A) {γ : ℝ≥0}

/-! ### Rates of convergence -/

section Rate

variable [Finite A] [Nonempty A]

/-- For `γ < 1` the distance from a bounded function `v` to the optimal value is at most
`‖v - T v‖ / (1 - γ)`. -/
theorem norm_sub_optimalValue_le (hγ : γ < 1) (v : BoundedFn S) :
    ‖v - M.optimalValue γ‖ ≤ ‖v - M.bellman γ v‖ / (1 - γ) := by
  simpa only [dist_eq_norm] using (M.contractingWith_bellman hγ).dist_le_of_fixedPoint v
    (M.bellman_optimalValue hγ)

/-- For `γ < 1` the iterates of value iteration approach the optimal value geometrically:
`‖T^k v - V⋆‖ ≤ γ^k ‖v - V⋆‖`. -/
theorem norm_iterate_bellman_sub_optimalValue_le (hγ : γ < 1) (v : BoundedFn S) (k : ℕ) :
    ‖(M.bellman γ)^[k] v - M.optimalValue γ‖ ≤ γ ^ k * ‖v - M.optimalValue γ‖ := by
  have h := ((M.lipschitzWith_bellman γ).iterate k).dist_le_mul v (M.optimalValue γ)
  rwa [Function.iterate_fixed (M.bellman_optimalValue hγ), dist_eq_norm, dist_eq_norm,
    NNReal.coe_pow] at h

/-- **A priori bound for value iteration.** For `γ < 1`,
`‖T^k v - V⋆‖ ≤ ‖v - T v‖ γ^k / (1 - γ)`. -/
theorem apriori_norm_iterate_bellman_sub_optimalValue_le (hγ : γ < 1) (v : BoundedFn S)
    (k : ℕ) :
    ‖(M.bellman γ)^[k] v - M.optimalValue γ‖ ≤ ‖v - M.bellman γ v‖ * γ ^ k / (1 - γ) := by
  calc
    _ ≤ γ ^ k * ‖v - M.optimalValue γ‖ := M.norm_iterate_bellman_sub_optimalValue_le hγ v k
    _ ≤ γ ^ k * (‖v - M.bellman γ v‖ / (1 - γ)) := by
      gcongr
      exact M.norm_sub_optimalValue_le hγ v
    _ = _ := by ring

/-- **Stopping bound for value iteration.** For `γ < 1`, one Bellman update of `v` is within
`γ / (1 - γ) ‖T v - v‖` of the optimal value. -/
theorem norm_bellman_sub_optimalValue_le (hγ : γ < 1) (v : BoundedFn S) :
    ‖M.bellman γ v - M.optimalValue γ‖ ≤ γ / (1 - γ) * ‖M.bellman γ v - v‖ := by
  calc
    _ ≤ γ * ‖v - M.optimalValue γ‖ := by
      simpa only [M.bellman_optimalValue hγ] using
        M.norm_bellman_sub_le γ v (M.optimalValue γ)
    _ ≤ γ * (‖v - M.bellman γ v‖ / (1 - γ)) := by
      gcongr
      exact M.norm_sub_optimalValue_le hγ v
    _ = _ := by rw [norm_sub_rev]; ring

end Rate

/-! ### The loss of a greedy policy -/

/-- **The greedy suboptimality bound.** For `γ < 1`, a deterministic stationary policy greedy for
a bounded function `v` has value within `2γ / (1 - γ) ‖v - V⋆‖` of the optimal value. -/
theorem norm_value_ofDet_sub_optimalValue_le_of_isGreedy [Fintype A] [Nonempty A] (hγ : γ < 1)
    {v : BoundedFn S} {π : S → A} (hπ : M.IsGreedy γ v π) :
    ‖M.value γ (ofDet π) - M.optimalValue γ‖ ≤ 2 * γ / (1 - γ) * ‖v - M.optimalValue γ‖ := by
  set V := M.value γ (ofDet π)
  set V' := M.optimalValue γ
  have hγ' : (γ : ℝ) < 1 := by exact_mod_cast hγ
  -- `T^π V = V`, `T^π v = T v` and `T V' = V'`, so `V - V'` splits through `T^π v = T v`.
  have hsplit : V - V' = (M.bellmanEval γ (ofDet π) V - M.bellmanEval γ (ofDet π) v) +
      (M.bellman γ v - M.bellman γ V') := by
    rw [M.bellmanEval_value hγ, (M.bellmanEval_ofDet_eq_bellman_iff γ π v).2 hπ,
      M.bellman_optimalValue hγ]
    abel
  have h₁ : ‖M.bellmanEval γ (ofDet π) V - M.bellmanEval γ (ofDet π) v‖ ≤ γ * ‖V - v‖ := by
    simpa only [dist_eq_norm] using (M.lipschitzWith_bellmanEval γ (ofDet π)).dist_le_mul V v
  have h₂ : ‖V - v‖ ≤ ‖V - V'‖ + ‖v - V'‖ := by
    simpa only [norm_sub_rev v V'] using norm_sub_le_norm_sub_add_norm_sub V V' v
  have h : ‖V - V'‖ ≤ γ * (‖V - V'‖ + ‖v - V'‖) + γ * ‖v - V'‖ := by
    calc
      _ ≤ ‖M.bellmanEval γ (ofDet π) V - M.bellmanEval γ (ofDet π) v‖ +
          ‖M.bellman γ v - M.bellman γ V'‖ := by
        rw [hsplit]
        exact norm_add_le _ _
      _ ≤ _ := add_le_add (h₁.trans (by gcongr)) (M.norm_bellman_sub_le γ v V')
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.2 hγ')]
  linarith

/-! ### Eventual optimality on a finite state space -/

omit [Countable S] in
/-- On a finite state space with finitely many actions, every deterministic policy greedy for a
function close enough to a bounded `w` is greedy for `w`. -/
theorem eventually_isGreedy_imp_isGreedy [Finite S] [Finite A] (γ : ℝ≥0) (w : BoundedFn S) :
    ∀ᶠ v : BoundedFn S in 𝓝 w, ∀ π : S → A, M.IsGreedy γ v π → M.IsGreedy γ w π := by
  -- The one-step value of an action, as a continuous function of the bounded value function.
  let f : S → A → BoundedFn S → ℝ := fun s a v ↦ M.reward s a + γ * M.expect v s a
  have hf (s : S) (a : A) : Continuous (f s a) :=
    continuous_const.add (continuous_const.mul (M.lipschitzWith_expect s a).continuous)
  -- A strict preference between two actions at `w` persists near `w`.
  have key (x : S × A × A) : ∀ᶠ v : BoundedFn S in 𝓝 w, f x.1 x.2.1 v ≤ f x.1 x.2.2 v →
      f x.1 x.2.1 w ≤ f x.1 x.2.2 w := by
    obtain ⟨s, a, b⟩ := x
    by_cases h : f s a w ≤ f s b w
    · exact Eventually.of_forall fun _ _ ↦ h
    · filter_upwards [((hf s b).tendsto w).eventually_lt ((hf s a).tendsto w) (not_le.1 h)]
        with v hv hle
      exact absurd hle (not_le.2 hv)
  filter_upwards [eventually_all.2 key] with v hv π hπ
  exact (M.isGreedy_iff γ w π).2 fun s a ↦ hv (s, a, π s) ((M.isGreedy_iff γ v π).1 hπ s a)

variable [Fintype A] [Nonempty A]

omit [Countable S] in
/-- On a finite state space and for `γ < 1`, every deterministic policy greedy for a function
close enough to the optimal value is optimal. -/
theorem eventually_isGreedy_imp_value_ofDet_eq_optimalValue [Finite S] (hγ : γ < 1) :
    ∀ᶠ v : BoundedFn S in 𝓝 (M.optimalValue γ), ∀ π : S → A, M.IsGreedy γ v π →
      M.value γ (ofDet π) = M.optimalValue γ :=
  (M.eventually_isGreedy_imp_isGreedy γ _).mono fun _ hv π hπ ↦
    M.value_eq_optimalValue_of_isGreedy hγ (hv π hπ)

omit [Countable S] in
/-- **Eventual optimality of value iteration.** On a finite state space and for `γ < 1`, from any
bounded starting function `v`, every deterministic policy greedy for the iterate `T^k v` is optimal
for all large enough `k`. -/
theorem eventually_isGreedy_iterate_bellman_imp_value_ofDet_eq_optimalValue [Finite S]
    (hγ : γ < 1) (v : BoundedFn S) :
    ∀ᶠ k in atTop, ∀ π : S → A, M.IsGreedy γ ((M.bellman γ)^[k] v) π →
      M.value γ (ofDet π) = M.optimalValue γ :=
  (M.tendsto_iterate_bellman hγ v).eventually
    (M.eventually_isGreedy_imp_value_ofDet_eq_optimalValue hγ)

end TauCeti.MDP
