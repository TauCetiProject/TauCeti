/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MDP.PolicyGradient.Value

/-!
# The support of the visitation vector

The discounted state-visitation vector `d^π_μ = (1 - γ) μ (1 - γ P^π)⁻¹` of a weight table `π`
cannot charge a state that the support of `μ` does not reach along the transitions that `π` uses.
This file records the consequences of that fact needed to compare policies that agree only on
part of the state space, as the iterates of natural policy gradient do:

* the visitation vector vanishes off every set `R` that contains the support of `μ` and that `π`
  does not leave;
* the support of the visitation vector of a nonnegative weight vector is a set of states that no
  action leaves, as soon as the policy plays every action with positive probability there; so a
  policy with positive entries has the largest visitation support among all policies;
* the averaged value `V^π(ρ)` depends only on the rows of `π` at the states its visitation vector
  charges, and the values and advantages at the states of a set that no action leaves depend
  only on the rows of the policy on that set.

The statements about policies are for a discount `γ < 1`. The conditions on leaving a set carry
the factor `γ`, so that for `γ = 0`, where `d^π_μ = μ` and the value is the mean reward, they hold
for every set.

## Main results

* `MDP.visitation_eq_smul_add_smul_vecMul`: the **visitation equation**
  `d^π_μ = (1 - γ) μ + γ d^π_μ P^π`.
* `MDP.support_visitation_subset`: for every weight table `π` and every discount, if `μ` vanishes
  off `R` and `γ P^π` has no entry from `R` to its complement, then `d^π_μ` vanishes off `R`.
* `MDP.support_visitation_subset_support_visitation`: for `μ ≥ 0` and a policy `π` with positive
  entries, `d^σ_μ` vanishes wherever `d^π_μ` does, for every weight table `σ`.
* `MDP.objective_eq_of_eqOn`: two policies that agree at the states charged by `d^π_ρ` have the
  same averaged value `V^π(ρ) = V^σ(ρ)`.
* `MDP.advantage_eq_of_eqOn`: two policies that agree on a set `R` that no action leaves have the
  same values and advantages at the states of `R`.
-/

public section

noncomputable section

open Finset Matrix
open scoped NNReal

namespace TauCeti.MDP

variable {S A : Type*} [Fintype A] [Fintype S] [DecidableEq S] {M : MDP S A} {γ : ℝ≥0}
  {π σ : S → A → ℝ}

/-- The **visitation equation**: wherever `1 - γ P^π` is invertible, in particular at a policy for
`γ < 1`, the visitation vector satisfies `d^π_μ = (1 - γ) μ + γ d^π_μ P^π`. -/
theorem visitation_eq_smul_add_smul_vecMul (hu : IsUnit (1 - (γ : ℝ) • M.transMatrix π))
    (μ : S → ℝ) :
    M.visitation γ μ π =
      (1 - (γ : ℝ)) • μ + (γ : ℝ) • (M.visitation γ μ π ᵥ* M.transMatrix π) := by
  -- The resolvent satisfies `N = 1 + N (γ P)`.
  have hN : Ring.inverse (1 - (γ : ℝ) • M.transMatrix π) =
      1 + Ring.inverse (1 - (γ : ℝ) • M.transMatrix π) * ((γ : ℝ) • M.transMatrix π) := by
    have h := Ring.inverse_mul_cancel _ hu
    rw [mul_sub, mul_one] at h
    exact sub_eq_iff_eq_add.1 h
  rw [visitation_def]
  conv_lhs => rw [hN]
  rw [vecMul_add, vecMul_one, ← vecMul_vecMul, vecMul_smul, smul_add, smul_vecMul, smul_comm]

/-- If a weight vector `μ` vanishes off a set `R` of states, and the discounted transition matrix
`γ P^π` of a weight table has no entry from `R` to its complement, then the visitation vector
`d^π_μ` vanishes off `R`. -/
theorem support_visitation_subset {μ : S → ℝ} {R : Set S} (hμ : Function.support μ ⊆ R)
    (hR : ∀ s ∈ R, ∀ s' ∉ R, (γ : ℝ) * M.transMatrix π s s' = 0) :
    Function.support (M.visitation γ μ π) ⊆ R := by
  classical
  by_cases hu : IsUnit (1 - (γ : ℝ) • M.transMatrix π)
  swap
  · intro s hs
    simp [visitation_def, Ring.inverse_non_unit _ hu] at hs
  -- The matrix `B = 1 - γ P^π` is block triangular for the splitting into `R` and its complement,
  -- so its block on the complement of `R` is invertible.
  have hB : ∀ s ∈ R, ∀ s' ∉ R, (1 - (γ : ℝ) • M.transMatrix π) s s' = 0 := fun s hs s' hs' ↦ by
    have hne : s ≠ s' := fun h ↦ hs' (by rwa [← h])
    rw [Matrix.sub_apply, one_apply_ne hne, Matrix.smul_apply, smul_eq_mul, hR s hs s' hs',
      sub_zero]
  set B := 1 - (γ : ℝ) • M.transMatrix π
  have hdet : (B.toBlock (· ∉ R) (· ∉ R)).det ≠ 0 := by
    have h := (isUnit_iff_isUnit_det B).1 hu
    rw [B.twoBlockTriangular_det' (· ∈ R) hB] at h
    exact (isUnit_of_mul_isUnit_right h).ne_zero
  -- The visitation vector solves `d B = (1 - γ) μ`; off `R` this reads `d_c B_cc = 0`.
  have heq : M.visitation γ μ π ᵥ* B = (1 - (γ : ℝ)) • μ := by
    rw [visitation_def, smul_vecMul, vecMul_vecMul, Ring.inverse_mul_cancel _ hu, vecMul_one]
  have hzero := eq_zero_of_vecMul_eq_zero hdet
    (v := fun i : {s // s ∉ R} ↦ M.visitation γ μ π i) <| funext fun j ↦ by
      have h := congrFun heq j
      rw [Pi.smul_apply, Function.notMem_support.1 fun h ↦ j.property (hμ h), smul_zero, vecMul,
        dotProduct, ← Fintype.sum_subtype_add_sum_subtype (· ∈ R),
        Fintype.sum_eq_zero _ fun i ↦ by rw [hB i i.property j j.property, mul_zero], zero_add] at h
      simpa [vecMul, dotProduct, toBlock_apply] using h
  intro s hs
  by_contra hsR
  exact hs (congrFun hzero ⟨s, hsR⟩)

/-- For `γ < 1`, a nonnegative weight vector `μ`, a policy `π` and an action `a` that `π` plays with
positive probability at a state `s` charged by `d^π_μ`: if `d^π_μ` vanishes at a state `s'`, then
`a` leads from `s` to `s'` with probability zero, or `γ = 0`. -/
theorem mul_trans_eq_zero_of_visitation_eq_zero (hγ : γ < 1) (hπ : IsChannel π) {μ : S → ℝ}
    (hμ : 0 ≤ μ) {s s' : S} {a : A} (hs : M.visitation γ μ π s ≠ 0)
    (hs' : M.visitation γ μ π s' = 0) (ha : 0 < π s a) :
    (γ : ℝ) * (M.trans s a s').toReal = 0 := by
  have hP := transMatrix_mem_rowStochastic (M := M) hπ
  have hγ' : (γ : ℝ) < 1 := by exact_mod_cast hγ
  have hd := visitation_nonneg (M := M) hγ hπ hμ
  have h := congrFun (visitation_eq_smul_add_smul_vecMul
    (isUnit_one_sub_smul_transMatrix (M := M) hγ hπ) μ) s'
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecMul, dotProduct, hs'] at h
  -- Both terms of the visitation equation at `s'` are nonnegative, so both vanish.
  have h₁ : 0 ≤ (1 - (γ : ℝ)) * μ s' := mul_nonneg (sub_nonneg.2 hγ'.le) (hμ s')
  have h₂ : (γ : ℝ) * (M.visitation γ μ π s * M.transMatrix π s s') ≤
      (γ : ℝ) * ∑ t, M.visitation γ μ π t * M.transMatrix π t s' :=
    mul_le_mul_of_nonneg_left (single_le_sum
      (f := fun t ↦ M.visitation γ μ π t * M.transMatrix π t s')
      (fun t _ ↦ mul_nonneg (hd t) (nonneg_of_mem_rowStochastic hP)) (mem_univ s)) γ.coe_nonneg
  have h₃ : π s a * (M.trans s a s').toReal ≤ M.transMatrix π s s' := by
    rw [transMatrix_apply]
    exact single_le_sum (f := fun b ↦ π s b * (M.trans s b s').toReal)
      (fun b _ ↦ mul_nonneg (hπ.nonneg s b) ENNReal.toReal_nonneg) (mem_univ a)
  have h₄ : (γ : ℝ) * (M.visitation γ μ π s * (π s a * (M.trans s a s').toReal)) = 0 := by
    refine le_antisymm ?_ (mul_nonneg γ.coe_nonneg
      (mul_nonneg (hd s) (mul_nonneg ha.le ENNReal.toReal_nonneg)))
    calc _ ≤ (γ : ℝ) * (M.visitation γ μ π s * M.transMatrix π s s') := by
          gcongr
          · exact hd s
      _ ≤ 0 := by linarith
  simpa [hs, ha.ne'] using h₄

omit [Fintype S] [DecidableEq S] in
/-- If no action leads, after discounting, from a state `s` to a state `s'`, then no weight table
does. -/
private theorem mul_transMatrix_eq_zero {s s' : S} (h : ∀ a, (γ : ℝ) * (M.trans s a s').toReal = 0)
    (σ : S → A → ℝ) : (γ : ℝ) * M.transMatrix σ s s' = 0 := by
  rw [transMatrix_apply, mul_sum]
  exact sum_eq_zero fun a _ ↦ by rw [mul_left_comm, h a, mul_zero]

/-- For a nonnegative weight vector `μ` and a policy `π` with positive entries, the visitation
vector of every weight table `σ` vanishes wherever `d^π_μ` does: a policy that plays every action
has the largest visitation support. -/
theorem support_visitation_subset_support_visitation (hγ : γ < 1) (hπ : IsChannel π)
    (hpos : ∀ s a, 0 < π s a) {μ : S → ℝ} (hμ : 0 ≤ μ) (σ : S → A → ℝ) :
    Function.support (M.visitation γ μ σ) ⊆ Function.support (M.visitation γ μ π) := by
  have hγ' : (0 : ℝ) < 1 - γ := sub_pos.2 (by exact_mod_cast hγ)
  refine support_visitation_subset (fun s hs ↦ ?_) fun s hs s' hs' ↦
    mul_transMatrix_eq_zero (fun a ↦ mul_trans_eq_zero_of_visitation_eq_zero hγ hπ hμ hs
      (Function.notMem_support.1 hs') (hpos s a)) σ
  -- The visitation vector dominates `(1 - γ) μ`, so it charges the support of `μ`.
  have h := smul_le_visitation (M := M) hγ hπ hμ s
  rw [Pi.smul_apply, smul_eq_mul] at h
  intro hd
  rw [hd] at h
  exact hs (le_antisymm (nonpos_of_mul_nonpos_right h hγ') (hμ s))

/-- Two policies that agree at every state charged by the visitation vector `d^π_ρ` of the first
have the same averaged value: `V^π(ρ) = V^σ(ρ)`. -/
theorem objective_eq_of_eqOn (hγ : γ < 1) (hπ : IsChannel π) (hσ : IsChannel σ) (ρ : S → ℝ)
    (h : Set.EqOn π σ (Function.support (M.visitation γ ρ π))) :
    M.objective γ ρ π = M.objective γ ρ σ := by
  refine sub_eq_zero.1 ?_
  rw [objective_sub_objective hγ hπ σ ρ]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun s _ ↦ ?_)
  by_cases hs : M.visitation γ ρ π s = 0
  · rw [hs, zero_mul]
  · rw [h hs, sum_mul_advantage_eq_zero hγ hσ s, mul_zero]

/-- Two policies that agree on a set `R` of states that `γ P^π` does not leave have the same
values at the states of `R`. -/
theorem policyValue_eqOn_of_eqOn (hγ : γ < 1) (hπ : IsChannel π) (hσ : IsChannel σ) {R : Set S}
    (hR : ∀ s ∈ R, ∀ s' ∉ R, (γ : ℝ) * M.transMatrix π s s' = 0) (h : Set.EqOn π σ R) :
    Set.EqOn (M.policyValue γ π) (M.policyValue γ σ) R := by
  intro s hs
  have hsupp : Function.support (Pi.single s 1 : S → ℝ) ⊆ R := by
    intro t ht
    by_contra htR
    exact ht (Pi.single_eq_of_ne (fun h ↦ htR (by rw [h]; exact hs)) 1)
  have key := objective_eq_of_eqOn hγ hπ hσ (Pi.single s 1)
    (h.mono (support_visitation_subset hsupp hR))
  simpa [objective_def, Pi.single_apply] using key

/-- Two policies that agree on a set `R` of states that no action leaves after discounting have
the same advantages at the states of `R`. -/
theorem advantage_eq_of_eqOn (hγ : γ < 1) (hπ : IsChannel π) (hσ : IsChannel σ) {R : Set S}
    (hR : ∀ s ∈ R, ∀ a, ∀ s' ∉ R, (γ : ℝ) * (M.trans s a s').toReal = 0) (h : Set.EqOn π σ R)
    {s : S} (hs : s ∈ R) : M.advantage γ π s = M.advantage γ σ s := by
  have hV := policyValue_eqOn_of_eqOn (M := M) hγ hπ hσ
    (fun s hs s' hs' ↦ mul_transMatrix_eq_zero (fun a ↦ hR s hs a s' hs') π) h
  funext a
  simp only [advantage_apply, policyQ_apply, hV hs, mul_sum]
  congr 2
  refine sum_congr rfl fun s' _ ↦ ?_
  by_cases hs' : s' ∈ R
  · rw [hV hs']
  · rw [← mul_assoc, ← mul_assoc, hR s hs a s' hs', zero_mul, zero_mul]

end TauCeti.MDP
