/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MDP.LinearProgram
public import TauCeti.Probability.MDP.Occupancy
import TauCeti.Probability.ProbabilityMassFunction.StdSimplex

/-!
# State-action occupancies and strong duality for discounted Markov decision processes

Let `M` be a Markov decision process with finitely many states and actions, `γ < 1` a discount and
`μ : S → ℝ` weights on the initial states. The **state-action occupancy** of a randomized
stationary policy `π` (`MDP.stateActionOccupancy`) is

  `x^π (s, a) = (∑ s₀, μ s₀ * M.occupancy γ π s₀ {s}) / (1 - γ) * π s a`,

the `μ`-weighted discounted number of visits to the state `s` followed by the action `a`. In matrix
form it is `(μ (1 - γ P^π)⁻¹) s * π s a`, where `P^π` is the transition matrix of `π`.

The vector `x^π` solves the flow equations of the dual linear program for every `μ`, and it is the
only solution `x` with `x (s, a) = π s a * ∑ b, x (s, b)`. So the feasible points of the dual
program are occupancies of policies: a feasible `x` is `x^π` exactly when
`π s a = x (s, a) / ∑ b, x (s, b)` at every state `s` where the denominator is not `0`. The dual
objective at `x^π` is the averaged value `∑ s, μ s * V^π s`. For `μ ≥ 0` the occupancy `x^π` is
feasible, so an optimal policy attains the bound of weak duality, and the maximum of the dual
program is `∑ s, μ s * V⋆ s`, the minimum of the primal program
(`MDP.isMinOn_sum_mul_optimalValue`).

## Main results

* `MDP.stateActionOccupancy_flow`, `MDP.isFeasibleOccupancy_stateActionOccupancy`: for `γ < 1`,
  `x^π` solves the flow equations, and it is a feasible occupancy if `μ ≥ 0`.
* `MDP.eq_stateActionOccupancy_iff`: for `γ < 1`, `x^π` is the only solution `x` of the flow
  equations with `x (s, a) = π s a * ∑ b, x (s, b)`.
* `MDP.IsFeasibleOccupancy.eq_stateActionOccupancy_iff`,
  `MDP.IsFeasibleOccupancy.exists_eq_stateActionOccupancy`: for `γ < 1`, the policies whose
  occupancy is a given feasible `x`, and their existence.
* `MDP.sum_reward_mul_stateActionOccupancy`: for `γ < 1`, the dual objective at `x^π` is
  `∑ s, μ s * V^π s`.
* `MDP.isGreatest_sum_reward_mul`: **strong duality**, for `γ < 1` and `μ ≥ 0`.
* `MDP.isMaxOn_sum_reward_mul_stateActionOccupancy_iff`: for `γ < 1` and `μ > 0`, `x^π` is optimal
  for the dual program if and only if `π` is an optimal policy.

## References

* M. L. Puterman, *Markov decision processes: discrete stochastic dynamic programming*, Wiley,
  1994, Theorems 6.9.1 and 6.9.4. The weights `μ` are positive there. Here positivity
  is assumed only where optimality of `x^π` is to imply optimality of `π`, and the flow equations,
  the recovery of a policy and the reward identity hold for real weights of any sign. The proofs
  here work with the matrix `(1 - γ P^π)⁻¹`.
-/

public section

noncomputable section

open Matrix
open scoped ENNReal NNReal

namespace TauCeti.MDP

variable {S A : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  (M : MDP S A) {γ : ℝ≥0}

/-! ### The state-action occupancy of a policy -/

/-- The **state-action occupancy** of a randomized stationary policy `π` for the discount `γ` and
the initial weights `μ`: the weight
`(∑ s₀, μ s₀ * M.occupancy γ π s₀ {s}) / (1 - γ) * π s a` at the pair `(s, a)`. -/
def stateActionOccupancy (γ : ℝ≥0) (μ : S → ℝ) (π : S → PMF A) (p : S × A) : ℝ :=
  (∑ s₀, μ s₀ * (M.occupancy γ π s₀).real {p.1}) / (1 - γ) * (π p.1 p.2).toReal

/-- The state-action occupancy at a pair `p = (s, a)`, unfolded. -/
theorem stateActionOccupancy_apply (γ : ℝ≥0) (μ : S → ℝ) (π : S → PMF A) (p : S × A) :
    M.stateActionOccupancy γ μ π p =
      (∑ s₀, μ s₀ * (M.occupancy γ π s₀).real {p.1}) / (1 - γ) * (π p.1 p.2).toReal := (rfl)

/-- At discount `0` the state-action occupancy at a pair `p = (s, a)` is `μ s * π s a`. -/
@[simp]
theorem stateActionOccupancy_zero_discount (μ : S → ℝ) (π : S → PMF A) (p : S × A) :
    M.stateActionOccupancy 0 μ π p = μ p.1 * (π p.1 p.2).toReal := by
  classical
  simp [stateActionOccupancy_apply, MeasureTheory.measureReal_def, Set.indicator_apply,
    apply_ite ENNReal.toReal]

variable [Fintype A]

/-- The total weight of a state `s` under the state-action occupancy is
`(∑ s₀, μ s₀ * M.occupancy γ π s₀ {s}) / (1 - γ)`. -/
theorem sum_stateActionOccupancy (γ : ℝ≥0) (μ : S → ℝ) (π : S → PMF A) (s : S) :
    ∑ a, M.stateActionOccupancy γ μ π (s, a) =
      (∑ s₀, μ s₀ * (M.occupancy γ π s₀).real {s}) / (1 - γ) := by
  simp only [stateActionOccupancy_apply, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]

/-- **The matrix form of the state-action occupancy.** For `γ < 1` its value at `p = (s, a)` is
`(μ (1 - γ P^π)⁻¹) s * π s a`. -/
theorem stateActionOccupancy_eq_vecMul [DecidableEq S] (hγ : γ < 1) (μ : S → ℝ) (π : S → PMF A)
    (p : S × A) :
    M.stateActionOccupancy γ μ π p =
      (μ ᵥ* Ring.inverse (1 - (γ : ℝ) • M.transMatrix fun s a ↦ (π s a).toReal)) p.1 *
        (π p.1 p.2).toReal := by
  have hγ' : (1 : ℝ) - γ ≠ 0 := (sub_pos.2 (NNReal.coe_lt_one.2 hγ)).ne'
  rw [stateActionOccupancy_apply, Finset.sum_div]
  congr 1
  simp only [M.occupancy_real_singleton hγ, visitation_def, single_one_vecMul, Pi.smul_apply,
    row_apply, smul_eq_mul, vecMul, dotProduct]
  exact Finset.sum_congr rfl fun s₀ _ ↦ by field_simp

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- The left side of the flow equations at a weight `(s, a) ↦ y s * π s a` is `y (1 - γ P^π)`. -/
private theorem flow_mul_toReal [DecidableEq S] (γ : ℝ≥0) (y : S → ℝ) (π : S → PMF A) (s' : S) :
    ∑ a, y s' * (π s' a).toReal -
        γ * ∑ p : S × A, (M.trans p.1 p.2 s').toReal * (y p.1 * (π p.1 p.2).toReal) =
      (y ᵥ* (1 - (γ : ℝ) • M.transMatrix fun s a ↦ (π s a).toReal)) s' := by
  rw [vecMul_sub, vecMul_one, vecMul_smul, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vecMul, dotProduct, transMatrix_apply,
    Fintype.sum_prod_type, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **The flow equations.** For `γ < 1` the state-action occupancy of a randomized stationary
policy satisfies the discounted flow equations for the initial weights `μ`, of any sign. -/
theorem stateActionOccupancy_flow (hγ : γ < 1) (μ : S → ℝ) (π : S → PMF A) (s' : S) :
    ∑ a, M.stateActionOccupancy γ μ π (s', a) -
      γ * ∑ p : S × A, (M.trans p.1 p.2 s').toReal * M.stateActionOccupancy γ μ π p = μ s' := by
  classical
  simp only [M.stateActionOccupancy_eq_vecMul hγ]
  rw [flow_mul_toReal, vecMul_vecMul,
    Ring.inverse_mul_cancel _ (isUnit_one_sub_smul_transMatrix hγ (isChannel_toReal π)), vecMul_one]

/-- For `γ < 1` and nonnegative initial weights, the state-action occupancy of a randomized
stationary policy is a feasible occupancy. -/
theorem isFeasibleOccupancy_stateActionOccupancy (hγ : γ < 1) {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s)
    (π : S → PMF A) : M.IsFeasibleOccupancy γ μ (M.stateActionOccupancy γ μ π) where
  nonneg p := by
    have hγ' : (0 : ℝ) ≤ 1 - γ := sub_nonneg.2 (NNReal.coe_le_one.2 hγ.le)
    rw [stateActionOccupancy_apply]
    exact mul_nonneg (div_nonneg (Finset.sum_nonneg fun s _ ↦
      mul_nonneg (hμ s) MeasureTheory.measureReal_nonneg) hγ') ENNReal.toReal_nonneg
  flow := M.stateActionOccupancy_flow hγ μ π

/-! ### Recovering the policy -/

/-- For `γ < 1`, a weight `x : S × A → ℝ`, of any sign, is the state-action occupancy of `π` if and
only if it solves the flow equations and `x (s, a) = π s a * ∑ b, x (s, b)` for all `s` and `a`. -/
theorem eq_stateActionOccupancy_iff (hγ : γ < 1) {μ : S → ℝ} {π : S → PMF A} {x : S × A → ℝ} :
    x = M.stateActionOccupancy γ μ π ↔
      (∀ s', ∑ a, x (s', a) - γ * ∑ p : S × A, (M.trans p.1 p.2 s').toReal * x p = μ s') ∧
        ∀ s a, (π s a).toReal * ∑ b, x (s, b) = x (s, a) := by
  classical
  refine ⟨?_, fun ⟨hflow, hπ⟩ ↦ ?_⟩
  · rintro rfl
    refine ⟨M.stateActionOccupancy_flow hγ μ π, fun s a ↦ ?_⟩
    rw [sum_stateActionOccupancy, stateActionOccupancy_apply, mul_comm]
  · set y : S → ℝ := fun s ↦ ∑ b, x (s, b)
    have hx (p : S × A) : x p = y p.1 * (π p.1 p.2).toReal := by rw [mul_comm, hπ]
    -- The flow equations read `y (1 - γ P^π) = μ`, so `y = μ (1 - γ P^π)⁻¹`.
    have hy : y ᵥ* (1 - (γ : ℝ) • M.transMatrix fun s a ↦ (π s a).toReal) = μ := by
      ext s'
      rw [← hflow s', ← flow_mul_toReal]
      simp only [hx]
    ext p
    rw [M.stateActionOccupancy_eq_vecMul hγ, ← hy, vecMul_vecMul, Ring.mul_inverse_cancel _
      (isUnit_one_sub_smul_transMatrix hγ (isChannel_toReal π)), vecMul_one, hx]

variable {M} {μ : S → ℝ} {x : S × A → ℝ}

/-- **The policies of a feasible occupancy.** For `γ < 1`, a feasible occupancy `x` is the
state-action occupancy of `π` if and only if `π s a = x (s, a) / ∑ b, x (s, b)` at every state `s`
where the denominator is not `0`. At the other states `π` is arbitrary. -/
theorem IsFeasibleOccupancy.eq_stateActionOccupancy_iff (hγ : γ < 1)
    (hx : M.IsFeasibleOccupancy γ μ x) {π : S → PMF A} :
    x = M.stateActionOccupancy γ μ π ↔
      ∀ s a, ∑ b, x (s, b) ≠ 0 → (π s a).toReal = x (s, a) / ∑ b, x (s, b) := by
  rw [M.eq_stateActionOccupancy_iff hγ, and_iff_right hx.flow]
  refine forall₂_congr fun s a ↦ ?_
  by_cases h : ∑ b, x (s, b) = 0
  · have ha := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hx.nonneg (s, b)).1 h a
      (Finset.mem_univ a)
    simp [h, ha]
  · simp [h, eq_div_iff]

/-- For `γ < 1`, every feasible occupancy is the state-action occupancy of a randomized stationary
policy. -/
theorem IsFeasibleOccupancy.exists_eq_stateActionOccupancy [Nonempty A] (hγ : γ < 1)
    (hx : M.IsFeasibleOccupancy γ μ x) :
    ∃ π : S → PMF A, x = M.stateActionOccupancy γ μ π := by
  have h (s : S) : ∃ q : PMF A, ∀ a, ∑ b, x (s, b) ≠ 0 →
      (q a).toReal = x (s, a) / ∑ b, x (s, b) := by
    by_cases hs : ∑ b, x (s, b) = 0
    · exact ⟨PMF.pure (Classical.arbitrary A), fun _ h ↦ (h hs).elim⟩
    · exact ⟨(Convexity.StdSimplex.normalize (fun b ↦ x (s, b))
        (fun b ↦ hx.nonneg (s, b)) hs).toPMF, fun a _ ↦ by
          rw [Convexity.StdSimplex.toReal_toPMF_apply, Convexity.StdSimplex.weights_normalize]⟩
  choose π hπ using h
  exact ⟨π, (hx.eq_stateActionOccupancy_iff hγ).2 hπ⟩

/-! ### Strong duality -/

variable (M)

/-- For `γ < 1`, the dual objective at the state-action occupancy of a randomized stationary policy
`π` is its value averaged over the initial weights: `∑ s, μ s * V^π s`. -/
theorem sum_reward_mul_stateActionOccupancy (hγ : γ < 1) (μ : S → ℝ) (π : S → PMF A) :
    ∑ p : S × A, M.reward p.1 p.2 * M.stateActionOccupancy γ μ π p =
      ∑ s, μ s * M.value γ π s := by
  classical
  calc ∑ p : S × A, M.reward p.1 p.2 * M.stateActionOccupancy γ μ π p
      = (μ ᵥ* Ring.inverse (1 - (γ : ℝ) • M.transMatrix fun s a ↦ (π s a).toReal)) ⬝ᵥ
          M.meanReward fun s a ↦ (π s a).toReal := by
        simp only [Fintype.sum_prod_type, M.stateActionOccupancy_eq_vecMul hγ, dotProduct,
          meanReward_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = μ ⬝ᵥ ⇑(M.value γ π) := by
        rw [← dotProduct_mulVec, ← policyValue_def, M.coe_value_eq_policyValue hγ]

variable [Nonempty A]

/-- For `γ < 1`, the dual objective `∑ (s, a), M.reward s a * x (s, a)` of a feasible occupancy `x`
is at most its value at the state-action occupancy of an optimal policy. The latter is itself
feasible if `μ ≥ 0` (`MDP.isFeasibleOccupancy_stateActionOccupancy`). -/
theorem isMaxOn_sum_reward_mul_stateActionOccupancy (hγ : γ < 1) (μ : S → ℝ) {π : S → PMF A}
    (hπ : M.value γ π = M.optimalValue γ) :
    IsMaxOn (fun x : S × A → ℝ ↦ ∑ p : S × A, M.reward p.1 p.2 * x p)
      {x | M.IsFeasibleOccupancy γ μ x} (M.stateActionOccupancy γ μ π) :=
  isMaxOn_iff.2 fun x hx ↦ by
    rw [M.sum_reward_mul_stateActionOccupancy hγ, hπ]
    exact hx.sum_reward_mul_le_optimalValue hγ

/-- **Strong duality.** For `γ < 1` and nonnegative initial weights `μ`, the largest value of the
dual objective `∑ (s, a), M.reward s a * x (s, a)` over the feasible occupancies `x` is
`∑ s, μ s * V⋆ s`, the least value of the primal objective. -/
theorem isGreatest_sum_reward_mul (hγ : γ < 1) {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s) :
    IsGreatest ((fun x : S × A → ℝ ↦ ∑ p : S × A, M.reward p.1 p.2 * x p) ''
      {x | M.IsFeasibleOccupancy γ μ x}) (∑ s, μ s * M.optimalValue γ s) := by
  obtain ⟨d, hd⟩ := M.exists_value_ofDet_eq_optimalValue hγ
  refine ⟨⟨M.stateActionOccupancy γ μ (ofDet d),
    M.isFeasibleOccupancy_stateActionOccupancy hγ hμ _, ?_⟩,
    Set.forall_mem_image.2 fun x hx ↦ hx.sum_reward_mul_le_optimalValue hγ⟩
  rw [← hd]
  exact M.sum_reward_mul_stateActionOccupancy hγ μ _

/-- For `γ < 1` and positive initial weights `μ`, the state-action occupancy of a randomized
stationary policy `π` maximizes the dual objective over the feasible occupancies if and only if `π`
is optimal. -/
theorem isMaxOn_sum_reward_mul_stateActionOccupancy_iff (hγ : γ < 1) {μ : S → ℝ}
    (hμ : ∀ s, 0 < μ s) {π : S → PMF A} :
    IsMaxOn (fun x : S × A → ℝ ↦ ∑ p : S × A, M.reward p.1 p.2 * x p)
      {x | M.IsFeasibleOccupancy γ μ x} (M.stateActionOccupancy γ μ π) ↔
        M.value γ π = M.optimalValue γ := by
  refine ⟨fun hmax ↦ ?_, M.isMaxOn_sum_reward_mul_stateActionOccupancy hγ μ⟩
  have hle (s : S) : μ s * M.value γ π s ≤ μ s * M.optimalValue γ s :=
    mul_le_mul_of_nonneg_left (M.value_le_optimalValue hγ π s) (hμ s).le
  obtain ⟨x, hx, hxV⟩ := (M.isGreatest_sum_reward_mul hγ fun s ↦ (hμ s).le).1
  have hge : ∑ s, μ s * M.optimalValue γ s ≤ ∑ s, μ s * M.value γ π s := by
    rw [← hxV, ← M.sum_reward_mul_stateActionOccupancy hγ]
    exact isMaxOn_iff.1 hmax x hx
  have heq := (Finset.sum_eq_sum_iff_of_le fun s _ ↦ hle s).1
    ((Finset.sum_le_sum fun s _ ↦ hle s).antisymm hge)
  exact lp.ext (funext fun s ↦ mul_left_cancel₀ (hμ s).ne' (heq s (Finset.mem_univ s)))

end TauCeti.MDP
