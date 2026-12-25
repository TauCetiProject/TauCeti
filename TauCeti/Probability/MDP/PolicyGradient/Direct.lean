/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Probability.MDP.PolicyGradient.Value
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Matrix.Normed

/-!
# The policy gradient theorem for the direct parametrization

On a finite Markov decision process, the value `V^π = (1 - γ P^π)⁻¹ r^π` of a weight table
`π : S → A → ℝ` (`TauCeti.MDP.policyValue`) is differentiable in the entries of `π` wherever
`1 - γ P^π` is invertible, in particular at every policy when `γ < 1`
(`TauCeti.MDP.isUnit_one_sub_smul_transMatrix`). This file computes its derivative, and the
derivative of the averaged value `V^π(μ) = ∑ s, μ s * V^π s` (`TauCeti.MDP.objective`), for the
sup norm on weight tables.

Differentiating `(1 - γ P^θ) V^θ = r^θ` in the direction `h` gives
`(1 - γ P^π) V' = r^h + γ P^h V^π`, and the entry of the right side at `s` is the `h`-weighted sum
`∑ a, h s a * Q^π s a` of the Q-function. Pairing with `μ` and recognising the
visitation vector `d^π_μ = (1 - γ) μ (1 - γ P^π)⁻¹` gives the policy gradient theorem.

## Main results

* `TauCeti.MDP.fderiv_policyValue`: where `1 - γ P^π` is invertible, the derivative of `θ ↦ V^θ`
  at `π` in the direction `h` is `(1 - γ P^π)⁻¹ (∑ a, h s a * Q^π s a)ₛ`.
* `TauCeti.MDP.fderiv_objective`: the **policy gradient theorem**: where moreover `γ ≠ 1`,
  the derivative of `θ ↦ V^θ(μ)` at `π` in the direction `h` is
  `∑ s, ∑ a, h s a * d^π_μ s * Q^π s a / (1 - γ)`, so
  `∂V^π(μ) / ∂π(a | s) = d^π_μ(s) Q^π(s, a) / (1 - γ)`.

## Implementation notes

The derivative of the matrix inverse is taken in the `L∞` operator norm on `Matrix S S ℝ`
(`Matrix.Norms.Operator`), with which matrices form a normed algebra. The statements involve only
weight tables, vectors and reals, so they do not depend on that choice of norm.

## References

* R. S. Sutton, D. McAllester, S. Singh and Y. Mansour, *Policy gradient methods for
  reinforcement learning with function approximation*, NeurIPS 1999, Theorem 1.
* A. Agarwal, S. M. Kakade, J. D. Lee and G. Mahajan, *On the theory of policy gradient methods:
  optimality, approximation, and distribution shift*, J. Mach. Learn. Res. **22** (2021), no. 98,
  equation (7).
-/

public section

noncomputable section

open Matrix
open scoped NNReal

namespace TauCeti.MDP

variable {S A : Type*} [Fintype S] [Fintype A] (M : MDP S A)

section Derivative

open scoped Matrix.Norms.Operator

-- Matrices carry the topology of the `L∞` operator norm, which `HasFDerivAt.ringInverse` and
-- `Matrix.isBoundedBilinearMap_mulVec` use through the scoped normed ring. It is the entrywise
-- topology by `rfl` (`Matrix.linftyOpTopologicalSpace_eq`), so the two instances agree.
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- The transition matrix `π ↦ P^π`, a continuous linear map of the weight table, for the topology
of the `L∞` operator norm on matrices. -/
private def transMatrixCLM : (S → A → ℝ) →L[ℝ] Matrix S S ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := M.transMatrix
      map_add' := fun π π' ↦ by
        ext s s'
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c π ↦ by
        ext s s'
        simp [Finset.mul_sum, mul_assoc] }

/-- The continuous linear map `transMatrixCLM` is the transition matrix. -/
private theorem coe_transMatrixCLM : ⇑(transMatrixCLM M) = M.transMatrix := (rfl)

/-- The mean reward `π ↦ r^π`, a continuous linear map of the weight table. -/
private def meanRewardCLM : (S → A → ℝ) →L[ℝ] S → ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := M.meanReward
      map_add' := fun π π' ↦ by
        ext s
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c π ↦ by
        ext s
        simp [Finset.mul_sum, mul_assoc] }

/-- The continuous linear map `meanRewardCLM` is the mean reward. -/
private theorem coe_meanRewardCLM : ⇑(meanRewardCLM M) = M.meanReward := (rfl)

variable [DecidableEq S] {M} {γ : ℝ≥0} {π : S → A → ℝ}

/-- Where `1 - γ P^π` is invertible, `θ ↦ V^θ` has at `π` the derivative
`h ↦ (1 - γ P^π)⁻¹ (∑ a, h s a * Q^π s a)ₛ`. -/
private theorem exists_hasFDerivAt_policyValue (hu : IsUnit (1 - (γ : ℝ) • M.transMatrix π)) :
    ∃ L : (S → A → ℝ) →L[ℝ] S → ℝ, HasFDerivAt (M.policyValue γ) L π ∧
      ∀ h, L h = Ring.inverse (1 - (γ : ℝ) • M.transMatrix π) *ᵥ
        fun s ↦ ∑ a, h s a * M.policyQ γ π s a := by
  -- `V^θ = (1 - γ P^θ)⁻¹ r^θ` is a bilinear expression in the inverse and the mean reward.
  have hP : HasFDerivAt (fun θ ↦ 1 - (γ : ℝ) • M.transMatrix θ)
      (-((γ : ℝ) • transMatrixCLM M)) π := by
    simpa only [sub_eq_add_neg, Pi.neg_apply, Pi.smul_apply] using
      ((coe_transMatrixCLM M ▸ (transMatrixCLM M).hasFDerivAt (x := π)).const_smul
        (γ : ℝ)).neg.const_add (1 : Matrix S S ℝ)
  have hV : M.policyValue γ = fun θ ↦
      Ring.inverse (1 - (γ : ℝ) • M.transMatrix θ) *ᵥ M.meanReward θ :=
    funext (M.policyValue_def γ)
  have hB := (isBoundedBilinearMap_mulVec (𝕜 := ℝ) (α := ℝ) (m := S) (n := S)).hasFDerivAt
    (Ring.inverse (1 - (γ : ℝ) • M.transMatrix π), M.meanReward π)
  have hc := hB.comp π
    ((hP.ringInverse hu).prodMk (coe_meanRewardCLM M ▸ (meanRewardCLM M).hasFDerivAt))
  rw [hV]
  refine ⟨_, hc, fun h ↦ ?_⟩
  -- The derivative is `N r^h + γ N P^h N r^π = N (r^h + γ P^h V^π)` with `N = (1 - γ P^π)⁻¹`.
  have hQ : (fun s ↦ ∑ a, h s a * M.policyQ γ π s a) =
      M.meanReward h + (γ : ℝ) • (M.transMatrix h *ᵥ M.policyValue γ π) := by
    ext s
    simp [M.sum_mul_policyQ]
  rw [hQ, policyValue_def]
  simp [IsBoundedBilinearMap.deriv_apply, ContinuousLinearMap.mulLeftRight_apply,
    coe_transMatrixCLM, coe_meanRewardCLM, mulVec_add, mulVec_smul, smul_mulVec, mulVec_mulVec,
    Matrix.mul_assoc]

end Derivative

variable [DecidableEq S] {M} {γ : ℝ≥0} {π : S → A → ℝ}

/-- Where `1 - γ P^π` is invertible, the value `θ ↦ V^θ` of weight tables is differentiable
at `π`. -/
theorem differentiableAt_policyValue (hu : IsUnit (1 - (γ : ℝ) • M.transMatrix π)) :
    DifferentiableAt ℝ (M.policyValue γ) π :=
  (exists_hasFDerivAt_policyValue hu).choose_spec.1.differentiableAt

/-- The derivative of the value of weight tables: where `1 - γ P^π` is invertible, the derivative
of `θ ↦ V^θ` at `π` in the direction `h` is `(1 - γ P^π)⁻¹` applied to the `h`-weighted sums
`∑ a, h s a * Q^π s a` of the Q-function. -/
theorem fderiv_policyValue (hu : IsUnit (1 - (γ : ℝ) • M.transMatrix π)) (h : S → A → ℝ) :
    fderiv ℝ (M.policyValue γ) π h =
      Ring.inverse (1 - (γ : ℝ) • M.transMatrix π) *ᵥ
        fun s ↦ ∑ a, h s a * M.policyQ γ π s a := by
  obtain ⟨L, hL, hLh⟩ := exists_hasFDerivAt_policyValue hu
  rw [hL.fderiv, hLh]

/-- Where `1 - γ P^π` is invertible, `θ ↦ V^θ(μ)` has at `π` the derivative
`h ↦ ∑ s, μ s * V' h s`, where `V'` is the derivative of `θ ↦ V^θ`. -/
private theorem hasFDerivAt_objective (hu : IsUnit (1 - (γ : ℝ) • M.transMatrix π))
    (μ : S → ℝ) :
    HasFDerivAt (M.objective γ μ)
      (∑ s, μ s • (ContinuousLinearMap.proj s ∘L fderiv ℝ (M.policyValue γ) π)) π := by
  have hJ : M.objective γ μ = fun θ ↦ ∑ s, μ s * M.policyValue γ θ s :=
    funext (M.objective_def γ μ)
  rw [hJ]
  exact HasFDerivAt.fun_sum fun s _ ↦
    (hasFDerivAt_pi'.1 (differentiableAt_policyValue hu).hasFDerivAt s).const_mul (μ s)

/-- Where `1 - γ P^π` is invertible, the averaged value `θ ↦ V^θ(μ)` of weight tables is
differentiable at `π`. -/
theorem differentiableAt_objective (hu : IsUnit (1 - (γ : ℝ) • M.transMatrix π)) (μ : S → ℝ) :
    DifferentiableAt ℝ (M.objective γ μ) π :=
  (hasFDerivAt_objective hu μ).differentiableAt

/-- **The policy gradient theorem** for the direct parametrization: where `1 - γ P^π` is
invertible (for instance at a policy, when `γ < 1`) and `γ ≠ 1`, the derivative of the averaged
value `θ ↦ V^θ(μ)` at `π` in the direction `h` is
`∑ s, ∑ a, h s a * d^π_μ s * Q^π s a / (1 - γ)`. So the partial derivative of `V^π(μ)` in the
entry `π(a | s)` is `d^π_μ(s) Q^π(s, a) / (1 - γ)`. -/
theorem fderiv_objective (hu : IsUnit (1 - (γ : ℝ) • M.transMatrix π)) (hγ : γ ≠ 1)
    (μ : S → ℝ) (h : S → A → ℝ) :
    fderiv ℝ (M.objective γ μ) π h =
      ∑ s, ∑ a, h s a * M.visitation γ μ π s * M.policyQ γ π s a / (1 - γ) := by
  have hγ' : (1 : ℝ) - γ ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hγ.symm)
  rw [(hasFDerivAt_objective hu μ).fderiv]
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, fderiv_policyValue hu]
  -- Pair `μ` with `(1 - γ P^π)⁻¹ g`, then move the inverse onto `μ` to form `d^π_μ / (1 - γ)`.
  rw [← dotProduct, dotProduct_mulVec]
  simp only [dotProduct, visitation_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  field_simp

/-- At discount `0` the averaged value `θ ↦ V^θ(μ) = ∑ s, μ s * ∑ a, θ s a * reward s a` is
linear, and its derivative at every weight table in the direction `h` is the constant
`∑ s, ∑ a, h s a * μ s * reward s a`. -/
theorem fderiv_objective_zero_discount (μ : S → ℝ) (h : S → A → ℝ) :
    fderiv ℝ (M.objective 0 μ) π h = ∑ s, ∑ a, h s a * μ s * M.reward s a := by
  rw [fderiv_objective (by simp) zero_ne_one μ h]
  simp

end TauCeti.MDP
