/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MDP.PolicyGradient.Direct

/-!
# Gradient domination for the direct parametrization

The averaged value `V^π(μ) = ∑ s, μ s * V^π s` (`TauCeti.MDP.objective`) of a finite discounted
Markov decision process is not concave in the policy `π`, but it is *gradient dominated*: the
gap `V^{π'}(ρ) - V^π(ρ)` to any policy `π'` is controlled by the largest directional derivative
of `θ ↦ V^θ(μ)` at `π` towards another policy, up to the factor `C / (1 - γ)`, where `C` bounds
the distribution mismatch `d^{π'}_ρ ≤ C μ` between the visitation vector of `π'` and the weight
vector `μ`. In particular, if no direction towards another policy increases `V^θ(μ)` to first
order at `π`, then `V^{π'}(ρ) ≤ V^π(ρ)` whenever `ρ ≥ 0` and `d^{π'}_ρ ≤ C μ` for some `C ≥ 0`;
when `μ` is positive at every state such a `C` exists for all `π'` and `ρ ≥ 0`, so `π` is then
optimal.

The directional derivative of `θ ↦ V^θ(μ)` at a policy `π` towards a table `πbar` with rows
summing to one is `(1 - γ)⁻¹ ∑ s, d^π_μ s ∑ a, πbar s a * A^π s a`, by the policy gradient theorem
(`TauCeti.MDP.fderiv_objective`). For `μ ≥ 0`, its value towards a table `πbar` that is greedy for
the advantage `A^π` is at least its value towards every policy, and is the largest one towards a
policy when `πbar` is itself a policy. The performance difference identity
(`TauCeti.MDP.objective_sub_objective`) then bounds the gap by the same greedy advantages
weighted by `d^{π'}_ρ`, and the comparison `d^π_ν ≥ (1 - γ) ν` for `ν = C μ ≥ 0`
(`TauCeti.MDP.smul_le_visitation`) closes the bound.

## Main results

* `TauCeti.MDP.fderiv_objective_sub`: the directional derivative of `θ ↦ V^θ(μ)` at a policy
  towards a table `πbar` with rows summing to one.
* `TauCeti.MDP.fderiv_objective_sub_le`: for `μ ≥ 0`, the directional derivative towards a table
  greedy for the advantage of `π` dominates the one towards every policy.
* `TauCeti.MDP.objective_sub_objective_le_fderiv`: **gradient domination**, for a greedy `πbar`:
  if `d^{π'}_ρ ≤ C μ` and `ρ ≥ 0`, then
  `V^{π'}(ρ) - V^π(ρ) ≤ C / (1 - γ) * ∂_{πbar - π} V^π(μ)`.
* `TauCeti.MDP.exists_isChannel_objective_sub_objective_le_fderiv`: the same bound towards some
  policy `πbar`, which can be taken deterministic and greedy.

## References

* A. Agarwal, S. M. Kakade, J. D. Lee and G. Mahajan, *On the theory of policy gradient methods:
  optimality, approximation, and distribution shift*, J. Mach. Learn. Res. **22** (2021), no. 98,
  Lemma 4 (stated there for an optimal `π'` and probability vectors `μ`, `ρ`).
-/

public section

noncomputable section

open scoped NNReal

namespace TauCeti.MDP

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] {M : MDP S A} {γ : ℝ≥0}
  {π π' πbar : S → A → ℝ}

/-- The directional derivative of the averaged value at a policy: at a policy `π` and for
`γ < 1`, the derivative of `θ ↦ V^θ(μ)` at `π` in the direction `πbar - π`, for a table `πbar` whose
rows sum to one, is `(1 - γ)⁻¹ ∑ s, d^π_μ s ∑ a, πbar s a * A^π s a`. -/
theorem fderiv_objective_sub (hγ : γ < 1) (hπ : IsChannel π) (hπbar : ∀ s, ∑ a, πbar s a = 1)
    (μ : S → ℝ) :
    fderiv ℝ (M.objective γ μ) π (πbar - π) =
      (1 - (γ : ℝ))⁻¹ * ∑ s, M.visitation γ μ π s * ∑ a, πbar s a * M.advantage γ π s a := by
  rw [fderiv_objective (isUnit_one_sub_smul_transMatrix hγ hπ) hγ.ne μ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  -- Since `∑ a, π s a * Q^π s a = V^π s` and the row `πbar s` sums to one, the
  -- `(πbar - π)`-weighted sum of `Q^π s` is the `πbar`-mean of `A^π s`.
  have key : ∑ a, (πbar - π) s a * M.policyQ γ π s a =
      ∑ a, πbar s a * M.advantage γ π s a := by
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
      sum_mul_policyQ_eq_policyValue hγ hπ, advantage_apply, mul_sub, ← Finset.sum_mul, hπbar,
      one_mul]
  rw [← key, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- Let `μ ≥ 0` and let `πbar` be a table with rows summing to one that is greedy for the
advantage of a policy `π` (at every state, its mean of `A^π s` dominates the advantage of every
action). Then the directional derivative of `θ ↦ V^θ(μ)` at `π` towards `πbar` is at least the
one towards every policy `σ`. It is the largest one towards a policy when `πbar` is itself a
policy; in general `πbar` may have negative entries, and the bound may be strict. -/
theorem fderiv_objective_sub_le (hγ : γ < 1) (hπ : IsChannel π) {μ : S → ℝ} (hμ : 0 ≤ μ)
    (hπbar : ∀ s, ∑ a, πbar s a = 1)
    (hgreedy : ∀ s a, M.advantage γ π s a ≤ ∑ b, πbar s b * M.advantage γ π s b)
    {σ : S → A → ℝ} (hσ : IsChannel σ) :
    fderiv ℝ (M.objective γ μ) π (σ - π) ≤ fderiv ℝ (M.objective γ μ) π (πbar - π) := by
  have hγ' : 0 ≤ (1 - (γ : ℝ))⁻¹ := inv_nonneg.2 (sub_nonneg.2 (by exact_mod_cast hγ.le))
  rw [fderiv_objective_sub hγ hπ hσ.sum_eq_one, fderiv_objective_sub hγ hπ hπbar]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
    (hσ.sum_mul_le s (hgreedy s)) (visitation_nonneg hγ hπ hμ s)) hγ'

/-- **Gradient domination** for the direct parametrization, towards a greedy table. Let `π` and
`π'` be policies, `γ < 1`, `ρ ≥ 0`, and `C` a real with `d^{π'}_ρ ≤ C μ` coordinatewise. For a
table `πbar` with rows summing to one that is greedy for the advantage of `π`,
`V^{π'}(ρ) - V^π(ρ) ≤ C / (1 - γ) * ∂_{πbar - π} V^π(μ)`.

For `μ ≥ 0` the directional derivative towards `πbar` is at least the one towards every policy
(`TauCeti.MDP.fderiv_objective_sub_le`), so it is the largest one when `πbar` is a policy. The
least admissible `C`, when `μ` has full support, is the distribution mismatch coefficient
`max_s d^{π'}_ρ s / μ s`. -/
theorem objective_sub_objective_le_fderiv (hγ : γ < 1) {μ ρ : S → ℝ} (hρ : 0 ≤ ρ)
    (hπ : IsChannel π) (hπ' : IsChannel π') (hπbar : ∀ s, ∑ a, πbar s a = 1)
    (hgreedy : ∀ s a, M.advantage γ π s a ≤ ∑ b, πbar s b * M.advantage γ π s b) {C : ℝ}
    (hC : ∀ s, M.visitation γ ρ π' s ≤ C * μ s) :
    M.objective γ ρ π' - M.objective γ ρ π ≤
      C / (1 - (γ : ℝ)) * fderiv ℝ (M.objective γ μ) π (πbar - π) := by
  have hγ' : 0 < 1 - (γ : ℝ) := sub_pos.2 (by exact_mod_cast hγ)
  -- The greedy means `m s = ∑ b, πbar s b * A^π s b` are nonnegative: they dominate the `π`-mean
  -- of the advantage, which is zero.
  set m : S → ℝ := fun s ↦ ∑ b, πbar s b * M.advantage γ π s b
  have hm : ∀ s, 0 ≤ m s := fun s ↦
    (sum_mul_advantage_eq_zero hγ hπ s).symm.le.trans (hπ.sum_mul_le s (hgreedy s))
  have hd' := visitation_nonneg (M := M) hγ hπ' hρ
  -- The weight vector `C μ` dominates `d^{π'}_ρ ≥ 0`, so `(1 - γ) C μ ≤ d^π_{C μ} = C d^π_μ`.
  have hle := smul_le_visitation (M := M) (μ := C • μ) hγ hπ fun s ↦ (hd' s).trans (hC s)
  rw [visitation_smul] at hle
  have hpt : ∀ s, M.visitation γ ρ π' s ≤ (1 - (γ : ℝ))⁻¹ * (C * M.visitation γ μ π s) := by
    intro s
    rw [le_inv_mul_iff₀ hγ']
    have h := hle s
    simp only [Pi.smul_apply, smul_eq_mul] at h
    exact (mul_le_mul_of_nonneg_left (hC s) hγ'.le).trans h
  rw [objective_sub_objective hγ hπ' π ρ, fderiv_objective_sub hγ hπ hπbar μ]
  calc (1 - (γ : ℝ))⁻¹ * ∑ s, M.visitation γ ρ π' s * ∑ a, π' s a * M.advantage γ π s a
      ≤ (1 - (γ : ℝ))⁻¹ * ∑ s, (1 - (γ : ℝ))⁻¹ * (C * M.visitation γ μ π s) * m s :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦
          (mul_le_mul_of_nonneg_left (hπ'.sum_mul_le s (hgreedy s)) (hd' s)).trans
            (mul_le_mul_of_nonneg_right (hpt s) (hm s))) (inv_nonneg.2 hγ'.le)
    _ = C / (1 - (γ : ℝ)) * ((1 - (γ : ℝ))⁻¹ * ∑ s, M.visitation γ μ π s * m s) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by ring

/-- **Gradient domination** for the direct parametrization. Let `π` and `π'` be policies,
`γ < 1`, `ρ ≥ 0`, and `C` a real with `d^{π'}_ρ ≤ C μ` coordinatewise. Then there is a policy
`πbar` with `V^{π'}(ρ) - V^π(ρ) ≤ C / (1 - γ) * ∂_{πbar - π} V^π(μ)`.

The policy `πbar` plays at every state an action of largest advantage `A^π`; for `μ ≥ 0` its
directional derivative is the largest one towards a policy (`TauCeti.MDP.fderiv_objective_sub_le`),
so for `C ≥ 0` the gap is at most `C / (1 - γ)` times the largest directional derivative of
`θ ↦ V^θ(μ)` at `π` towards a policy. -/
theorem exists_isChannel_objective_sub_objective_le_fderiv (hγ : γ < 1) {μ ρ : S → ℝ}
    (hρ : 0 ≤ ρ) (hπ : IsChannel π) (hπ' : IsChannel π') {C : ℝ}
    (hC : ∀ s, M.visitation γ ρ π' s ≤ C * μ s) :
    ∃ πbar : S → A → ℝ, IsChannel πbar ∧
      M.objective γ ρ π' - M.objective γ ρ π ≤
        C / (1 - (γ : ℝ)) * fderiv ℝ (M.objective γ μ) π (πbar - π) := by
  classical
  -- At every state the actions are nonempty, since the row `π s` sums to one, so the advantage
  -- has a maximiser `d s`.
  have hmax : ∀ s, ∃ a, ∀ b, M.advantage γ π s b ≤ M.advantage γ π s a := fun s ↦ by
    have : Nonempty A := by
      by_contra h
      rw [not_nonempty_iff] at h
      simpa using hπ.sum_eq_one s
    exact Finite.exists_max (M.advantage γ π s)
  choose d hd using hmax
  have hdet : IsChannel fun s ↦ (Pi.single (d s) 1 : A → ℝ) :=
    ⟨fun s a ↦ by by_cases h : a = d s <;> simp [h], fun s ↦ by simp⟩
  refine ⟨_, hdet, objective_sub_objective_le_fderiv hγ hρ hπ hπ' hdet.sum_eq_one
    (fun s a ↦ ?_) hC⟩
  simpa [Pi.single_apply] using hd s a

end TauCeti.MDP
