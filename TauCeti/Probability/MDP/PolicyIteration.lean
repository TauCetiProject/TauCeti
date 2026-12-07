/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MDP.Optimality
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Policy improvement and policy iteration for a discounted Markov decision process

For a discount `γ < 1`, the evaluation operator `T^π = M.bellmanEval γ π` of a randomized
stationary policy is a monotone contraction whose fixed point is the value `V^π = M.value γ π`.
Hence a bounded function `v` with `v ≤ T^π v` lies below `V^π`, strictly at every state where
`v < T^π v`. Applied to `v = V^σ` for another policy `σ`, this is the **policy improvement
theorem**: if one step of `π` followed by `σ` does at least as well as `σ`, then `π` does at least
as well as `σ`, and strictly better wherever the one step is strictly better.

A deterministic policy `π` greedy for `V^σ` satisfies `T^π V^σ = T V^σ ≥ T^σ V^σ = V^σ`, so it
improves on `σ`, and in fact `T V^σ ≤ V^π ≤ V⋆`. **Policy iteration** (`MDP.IsPolicyIteration`)
starts from a deterministic stationary policy and replaces the current policy by one greedy for
its value. Its values increase, dominate the value-iteration iterates `T^k V^(π 0)`, and so
converge to the optimal value `V⋆` at least as fast as value iteration:
`‖V^(π k) - V⋆‖ ≤ γ^k ‖V^(π 0) - V⋆‖`.

On a finite state space, if the new policy keeps the current action at every state where that
action already maximizes the one-step value, then the values increase strictly at some state
until the policy stops changing, and a policy that no longer changes is greedy for its own value,
hence optimal. Distinct values force distinct policies, and there are `|A|^|S|` deterministic
policies, so the sequence is constant and optimal from step `|A|^|S| - 1` on.

## Main results

* `MDP.le_value_of_le_bellmanEval`, `MDP.lt_value_of_lt_bellmanEval`: the policy improvement
  theorem, for `v ≤ T^π v`.
* `MDP.bellman_value_le_value_ofDet_of_isGreedy`, `MDP.value_le_value_ofDet_of_isGreedy`: a
  deterministic policy greedy for `V^σ` has value at least `T V^σ ≥ V^σ`;
  `MDP.norm_value_ofDet_sub_optimalValue_le_of_isGreedy_value`: its distance to `V⋆` is at most
  `γ` times that of `V^σ`.
* `MDP.exists_isPolicyIteration`: policy iteration can be started from every deterministic
  policy.
* `MDP.IsPolicyIteration.monotone_value`, `MDP.IsPolicyIteration.iterate_bellman_le_value`,
  `MDP.IsPolicyIteration.norm_value_sub_optimalValue_le` and
  `MDP.IsPolicyIteration.tendsto_value`: the values of policy iteration increase, dominate value
  iteration and converge to `V⋆` at rate `γ^k`.
* `MDP.IsPolicyIteration.apply_succ_eq_of_card_pow_le`,
  `MDP.IsPolicyIteration.value_eq_optimalValue_of_card_pow_le`: on a finite state space and with
  the tie-breaking rule above, the policies are constant and optimal once
  `|A|^|S| ≤ k + 1`.

## References

* R. A. Howard, *Dynamic programming and Markov processes*, MIT Press, 1960, Chapter 7.
* M. L. Puterman, *Markov decision processes: discrete stochastic dynamic programming*, Wiley,
  1994, Proposition 6.4.1 and Theorems 6.4.2 and 6.4.6.
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal

namespace TauCeti.MDP

variable {S A : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  [Fintype A] (M : MDP S A) {γ : ℝ≥0}

/-! ### Policy improvement -/

/-- **Policy improvement.** For `γ < 1`, a bounded function that is at most its update `T^π v`
under the evaluation operator of a randomized stationary policy `π` is at most the value of
`π`. For `v = V^σ` this says that `π` does at least as well as `σ` when `V^σ ≤ T^π V^σ`. -/
theorem le_value_of_le_bellmanEval (hγ : γ < 1) (π : S → PMF A) {v : BoundedFn S}
    (hv : ∀ s, v s ≤ M.bellmanEval γ π v s) (s : S) : v s ≤ M.value γ π s := by
  -- By definition, `≤` of the lifted preorder is the pointwise `≤` of the coercions.
  let : Preorder (BoundedFn S) := Preorder.lift fun w : BoundedFn S ↦ ⇑w
  have hm : Monotone (M.bellmanEval γ π) := fun _ _ h ↦ M.bellmanEval_mono γ π h
  exact ge_of_tendsto' (((lp.lipschitzWith_one_eval ∞ s).continuous.tendsto _).comp
    (M.tendsto_iterate_bellmanEval hγ π v)) fun k ↦
      hm.monotone_iterate_of_le_map hv (Nat.zero_le k) s

/-- **Strict policy improvement.** For `γ < 1`, if a bounded function `v` is at most `T^π v`
everywhere and strictly below it at a state `s`, then it is strictly below the value of `π`
at `s`. For `v = V^σ` this says that `π` does strictly better than `σ` at every state where
`V^σ < T^π V^σ`. -/
theorem lt_value_of_lt_bellmanEval (hγ : γ < 1) (π : S → PMF A) {v : BoundedFn S}
    (hv : ∀ s, v s ≤ M.bellmanEval γ π v s) {s : S} (hs : v s < M.bellmanEval γ π v s) :
    v s < M.value γ π s := by
  rw [← M.bellmanEval_value hγ π]
  exact hs.trans_le (M.bellmanEval_mono γ π (M.le_value_of_le_bellmanEval hγ π hv) s)

/-! ### Greedy improvement -/

section Greedy

variable [Nonempty A]

/-- For `γ < 1`, a deterministic policy greedy for the value `V^σ` of a randomized stationary
policy `σ` has value at least `T V^σ`, the Bellman update of `V^σ`. -/
theorem bellman_value_le_value_ofDet_of_isGreedy (hγ : γ < 1) (σ : S → PMF A) {π : S → A}
    (hπ : M.IsGreedy γ (M.value γ σ) π) (s : S) :
    M.bellman γ (M.value γ σ) s ≤ M.value γ (ofDet π) s := by
  have hT := (M.bellmanEval_ofDet_eq_bellman_iff γ π _).2 hπ
  -- `V^σ = T^σ V^σ ≤ T V^σ = T^π V^σ`, so `V^σ ≤ V^π` by policy improvement.
  have hle (s : S) : M.value γ σ s ≤ M.bellmanEval γ (ofDet π) (M.value γ σ) s := by
    rw [hT]
    exact M.value_le_bellman_value hγ σ s
  calc M.bellman γ (M.value γ σ) s = M.bellmanEval γ (ofDet π) (M.value γ σ) s := by rw [hT]
    _ ≤ M.bellmanEval γ (ofDet π) (M.value γ (ofDet π)) s :=
      M.bellmanEval_mono γ _ (M.le_value_of_le_bellmanEval hγ _ hle) s
    _ = M.value γ (ofDet π) s := by rw [M.bellmanEval_value hγ]

/-- For `γ < 1`, a deterministic policy greedy for the value of a randomized stationary policy `σ`
does at least as well as `σ`. -/
theorem value_le_value_ofDet_of_isGreedy (hγ : γ < 1) (σ : S → PMF A) {π : S → A}
    (hπ : M.IsGreedy γ (M.value γ σ) π) (s : S) :
    M.value γ σ s ≤ M.value γ (ofDet π) s :=
  (M.value_le_bellman_value hγ σ s).trans (M.bellman_value_le_value_ofDet_of_isGreedy hγ σ hπ s)

/-- **One step of policy iteration.** For `γ < 1`, a deterministic policy greedy for the value of
a randomized stationary policy `σ` is at least `γ` times closer to the optimal value than `σ`. -/
theorem norm_value_ofDet_sub_optimalValue_le_of_isGreedy_value (hγ : γ < 1) (σ : S → PMF A)
    {π : S → A} (hπ : M.IsGreedy γ (M.value γ σ) π) :
    ‖M.value γ (ofDet π) - M.optimalValue γ‖ ≤ γ * ‖M.value γ σ - M.optimalValue γ‖ := by
  refine lp.norm_le_of_forall_le (by positivity) fun s ↦ ?_
  -- `T V^σ ≤ V^π ≤ V⋆ = T V⋆`, and `T` is `γ`-Lipschitz.
  have h₁ := M.bellman_value_le_value_ofDet_of_isGreedy hγ σ hπ s
  have h₂ := M.value_le_optimalValue hγ (ofDet π) s
  have h₃ := (le_abs_self _).trans <| lp.infty_abs_apply_sub_le_norm
    (M.bellman γ (M.optimalValue γ)) (M.bellman γ (M.value γ σ)) s
  have h₄ := M.norm_bellman_sub_le γ (M.optimalValue γ) (M.value γ σ)
  rw [M.bellman_optimalValue hγ] at h₃ h₄
  rw [norm_sub_rev (M.optimalValue γ) (M.value γ σ)] at h₄
  rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith

/-! ### Policy iteration -/

omit [Nonempty A] in
/-- A sequence `π` of deterministic stationary policies is generated by **policy iteration** with
discount `γ` when each policy `π (k + 1)` is greedy for the value of the previous one. -/
def IsPolicyIteration (γ : ℝ≥0) (π : ℕ → S → A) : Prop :=
  ∀ k, M.IsGreedy γ (M.value γ (ofDet (π k))) (π (k + 1))

omit [Countable S] [MeasurableSingletonClass S] [Nonempty A] in
/-- The defining property of policy iteration. -/
theorem isPolicyIteration_iff (γ : ℝ≥0) (π : ℕ → S → A) :
    M.IsPolicyIteration γ π ↔ ∀ k, M.IsGreedy γ (M.value γ (ofDet (π k))) (π (k + 1)) :=
  Iff.rfl

omit [Countable S] [MeasurableSingletonClass S] in
/-- Policy iteration can be started from every deterministic stationary policy. -/
theorem exists_isPolicyIteration (γ : ℝ≥0) (π₀ : S → A) :
    ∃ π : ℕ → S → A, π 0 = π₀ ∧ M.IsPolicyIteration γ π := by
  choose g hg using fun v : S → ℝ ↦ M.exists_isGreedy γ v
  refine ⟨fun k ↦ (fun π ↦ g (M.value γ (ofDet π)))^[k] π₀, rfl, fun k ↦ ?_⟩
  dsimp only
  rw [Function.iterate_succ_apply']
  exact hg _

namespace IsPolicyIteration

variable {M} {π : ℕ → S → A}

/-- For `γ < 1` the values of policy iteration increase. -/
theorem monotone_value (hπ : M.IsPolicyIteration γ π) (hγ : γ < 1) :
    Monotone fun k ↦ ⇑(M.value γ (ofDet (π k))) :=
  monotone_nat_of_le_succ fun k s ↦ M.value_le_value_ofDet_of_isGreedy hγ _ (hπ k) s

/-- For `γ < 1` the values of policy iteration dominate the iterates of value iteration started
from the value of the first policy. -/
theorem iterate_bellman_le_value (hπ : M.IsPolicyIteration γ π) (hγ : γ < 1) (k : ℕ) (s : S) :
    (M.bellman γ)^[k] (M.value γ (ofDet (π 0))) s ≤ M.value γ (ofDet (π k)) s := by
  induction k generalizing s with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (M.bellman_mono γ ih s).trans (M.bellman_value_le_value_ofDet_of_isGreedy hγ _ (hπ k) s)

/-- **The rate of policy iteration.** For `γ < 1` the values of policy iteration approach the
optimal value at least as fast as value iteration: `‖V^(π k) - V⋆‖ ≤ γ^k ‖V^(π 0) - V⋆‖`. -/
theorem norm_value_sub_optimalValue_le (hπ : M.IsPolicyIteration γ π) (hγ : γ < 1) (k : ℕ) :
    ‖M.value γ (ofDet (π k)) - M.optimalValue γ‖ ≤
      γ ^ k * ‖M.value γ (ofDet (π 0)) - M.optimalValue γ‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc _ ≤ γ * ‖M.value γ (ofDet (π k)) - M.optimalValue γ‖ :=
          M.norm_value_ofDet_sub_optimalValue_le_of_isGreedy_value hγ _ (hπ k)
      _ ≤ γ * (γ ^ k * ‖M.value γ (ofDet (π 0)) - M.optimalValue γ‖) := by gcongr
      _ = _ := by rw [pow_succ']; ring

/-- For `γ < 1` the values of policy iteration converge to the optimal value. -/
theorem tendsto_value (hπ : M.IsPolicyIteration γ π) (hγ : γ < 1) :
    Tendsto (fun k ↦ M.value γ (ofDet (π k))) atTop (𝓝 (M.optimalValue γ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (hπ.norm_value_sub_optimalValue_le hγ) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one γ.coe_nonneg
    (NNReal.coe_lt_one.2 hγ)).mul_const ‖M.value γ (ofDet (π 0)) - M.optimalValue γ‖

omit [Nonempty A] in
/-- For `γ < 1`, policy iteration improves the value strictly at every state where the current
action does not maximize the one-step value of the current value. -/
theorem value_lt_value_succ (hπ : M.IsPolicyIteration γ π) (hγ : γ < 1) {k : ℕ} {s : S}
    {a : A} (ha : M.reward s (π k s) + γ * M.expect (M.value γ (ofDet (π k))) s (π k s) <
      M.reward s a + γ * M.expect (M.value γ (ofDet (π k))) s a) :
    M.value γ (ofDet (π k)) s < M.value γ (ofDet (π (k + 1))) s := by
  set V := M.value γ (ofDet (π k))
  have hV (s : S) : V s = M.reward s (π k s) + γ * M.expect V s (π k s) := by
    rw [← M.bellmanEval_ofDet_apply, M.bellmanEval_value hγ]
  refine M.lt_value_of_lt_bellmanEval hγ _ (fun s ↦ ?_) ?_
  · rw [hV s, M.bellmanEval_ofDet_apply]
    exact (M.isGreedy_iff γ V _).1 (hπ k) s (π k s)
  · rw [hV s, M.bellmanEval_ofDet_apply]
    exact ha.trans_le ((M.isGreedy_iff γ V _).1 (hπ k) s a)

/-- For `γ < 1`, a policy of policy iteration that is not changed by the next step is optimal. -/
theorem value_eq_optimalValue_of_apply_succ_eq (hπ : M.IsPolicyIteration γ π) (hγ : γ < 1)
    {k : ℕ} (hk : π (k + 1) = π k) : M.value γ (ofDet (π k)) = M.optimalValue γ := by
  have h := hπ k
  rw [hk] at h
  exact (M.value_ofDet_eq_optimalValue_iff_isGreedy_value hγ _).2 h

section Finite

omit [Countable S]
variable [Finite S]

/-- On a finite state space and for `γ < 1`, let policy iteration keep the current action at every
state where it maximizes the one-step value of the current value. Then the policy no longer
changes at step `k` once `|A|^|S| ≤ k + 1`: until it stops changing the values increase strictly,
so the policies are distinct, and there are only `|A|^|S|` deterministic policies. -/
theorem apply_succ_eq_of_card_pow_le (hπ : M.IsPolicyIteration γ π) (hγ : γ < 1)
    (htie : ∀ k s, (∀ a, M.reward s a + γ * M.expect (M.value γ (ofDet (π k))) s a ≤
      M.reward s (π k s) + γ * M.expect (M.value γ (ofDet (π k))) s (π k s)) →
        π (k + 1) s = π k s)
    {k : ℕ} (hk : Nat.card A ^ Nat.card S ≤ k + 1) : π (k + 1) = π k := by
  -- Once a policy repeats, it is greedy for its own value, so the tie-breaking rule keeps it.
  have hstep (j : ℕ) (hj : π (j + 1) = π j) : π (j + 2) = π (j + 1) := by
    funext s
    refine htie (j + 1) s fun a ↦ ?_
    have h := (M.isGreedy_iff γ _ _).1 (hπ j) s a
    rwa [← hj] at h
  have hconst (j : ℕ) (hj : π (j + 1) = π j) (i : ℕ) (hji : j ≤ i) : π (i + 1) = π i := by
    induction i, hji using Nat.le_induction with
    | base => exact hj
    | succ i _ ih => exact hstep i ih
  by_contra hne
  have hne' (j : ℕ) (hj : j ≤ k) : π (j + 1) ≠ π j := fun h ↦ hne (hconst j h k hj)
  -- Before that, the values increase strictly, so the policies `π 0, …, π (k + 1)` are distinct.
  set V : ℕ → S → ℝ := fun i ↦ ⇑(M.value γ (ofDet (π i)))
  have hlt (j : ℕ) (hj : j ≤ k) : V j < V (j + 1) := by
    refine Pi.lt_def.2 ⟨hπ.monotone_value hγ (Nat.le_succ j), ?_⟩
    obtain ⟨s, hs⟩ := Function.ne_iff.1 (hne' j hj)
    have h : ¬∀ a, M.reward s a + γ * M.expect (M.value γ (ofDet (π j))) s a ≤
        M.reward s (π j s) + γ * M.expect (M.value γ (ofDet (π j))) s (π j s) :=
      fun h ↦ hs (htie j s h)
    simp only [not_forall, not_le] at h
    obtain ⟨a, ha⟩ := h
    exact ⟨s, hπ.value_lt_value_succ hγ ha⟩
  have hinj : Function.Injective fun i : Fin (k + 2) ↦ π i := by
    intro i j hij
    by_contra h
    wlog hlt' : i < j generalizing i j
    · exact this hij.symm (Ne.symm h) (lt_of_le_of_ne (not_lt.1 hlt') (Ne.symm h))
    have hV : V i < V j := (hlt i (by omega)).trans_le
      (hπ.monotone_value hγ (show (i : ℕ) + 1 ≤ j by omega))
    exact hV.ne (congrArg (fun p ↦ ⇑(M.value γ (ofDet p))) hij)
  have hcard := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_fun] at hcard
  omega

/-- On a finite state space and for `γ < 1`, policy iteration with the tie-breaking rule of
`MDP.IsPolicyIteration.apply_succ_eq_of_card_pow_le` reaches the optimal value once
`|A|^|S| ≤ k + 1`. -/
theorem value_eq_optimalValue_of_card_pow_le (hπ : M.IsPolicyIteration γ π) (hγ : γ < 1)
    (htie : ∀ k s, (∀ a, M.reward s a + γ * M.expect (M.value γ (ofDet (π k))) s a ≤
      M.reward s (π k s) + γ * M.expect (M.value γ (ofDet (π k))) s (π k s)) →
        π (k + 1) s = π k s)
    {k : ℕ} (hk : Nat.card A ^ Nat.card S ≤ k + 1) :
    M.value γ (ofDet (π k)) = M.optimalValue γ :=
  hπ.value_eq_optimalValue_of_apply_succ_eq hγ (hπ.apply_succ_eq_of_card_pow_le hγ htie hk)

end Finite

end IsPolicyIteration

end Greedy

end TauCeti.MDP
