/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Softmax.Basic
public import TauCeti.Probability.MDP.PolicyGradient.Direct

/-!
# The policy gradient theorem for the softmax parametrization

The *softmax parametrization* of policies of a finite Markov decision process assigns to a table
of scores `θ : S → A → ℝ` the policy `π_θ s = softmax (θ s)`, that is
`π_θ (a | s) = exp θ(s, a) / ∑ b, exp θ(s, b)` (`TauCeti.MDP.softmaxPolicy`). Every policy with
full support arises so, and the parameters `θ` range over a whole vector space, so the averaged
value `θ ↦ V^{π_θ}(μ)` can be maximised by unconstrained gradient ascent.

This file computes the gradient of `θ ↦ V^{π_θ}(μ)`. By the chain rule through the policy gradient
theorem for the direct parametrization (`TauCeti.MDP.fderiv_objective`) and the Jacobian of the
softmax map (`TauCeti.hasFDerivAt_softmax`), the Q-function is replaced by the advantage, because
the softmax Jacobian centres the Q-function at its `π_θ`-mean, which is the value.

## Main definitions

* `TauCeti.MDP.softmaxPolicy θ`: the softmax policy `π_θ s = softmax (θ s)`.
* `TauCeti.MDP.softmaxGrad γ μ θ`: the gradient of `θ ↦ V^{π_θ}(μ)`, the vector of the partial
  derivatives `∂V^{π_θ}(μ) / ∂θ(s, a)` indexed by `S × A`.

## Main results

* `TauCeti.MDP.fderiv_softmaxPolicy_apply`: the derivative of `θ ↦ π_θ` in the direction `h` is,
  at each state `s`, the softmax Jacobian at `θ s` applied to `h s`.
* `TauCeti.MDP.fderiv_objective_softmaxPolicy`: the **policy gradient theorem** for the softmax
  parametrization: for `γ < 1`, the derivative of `θ ↦ V^{π_θ}(μ)` in the direction `h` is
  `∑ s, ∑ a, h s a * d^{π_θ}_μ s * π_θ (a | s) * A^{π_θ} s a / (1 - γ)`.
* `TauCeti.MDP.softmaxGrad_apply`: `∂V^{π_θ}(μ) / ∂θ(s, a) = d^{π_θ}_μ s π_θ (a | s) A^{π_θ} s a /
  (1 - γ)`, and `TauCeti.MDP.sum_softmaxGrad`: these partial derivatives sum to zero over the
  actions at every state.

## References

* A. Agarwal, S. M. Kakade, J. D. Lee and G. Mahajan, *On the theory of policy gradient methods:
  optimality, approximation, and distribution shift*, J. Mach. Learn. Res. **22** (2021), no. 98,
  equation (10) and Lemma 40.
* J. Mei, C. Xiao, Cs. Szepesvári and D. Schuurmans, *On the global convergence rates of softmax
  policy gradient methods*, ICML 2020, Lemma 1.
-/

public section

noncomputable section

open Matrix
open scoped NNReal

namespace TauCeti.MDP

variable {S A : Type*} [Fintype A]

/-! ### The softmax parametrization -/

/-- The **softmax policy** `π_θ s = softmax (θ s)` of a table of scores `θ : S → A → ℝ`, so
`π_θ (a | s) = exp θ(s, a) / ∑ b, exp θ(s, b)`. It is a policy when `A` is nonempty
(`TauCeti.MDP.isPolicy_softmaxPolicy`). -/
def softmaxPolicy (θ : S → A → ℝ) : S → A → ℝ :=
  fun s ↦ softmax (θ s)

/-- The row of the softmax policy at a state is the softmax of the scores at that state. -/
@[simp]
theorem softmaxPolicy_apply (θ : S → A → ℝ) (s : S) : softmaxPolicy θ s = softmax (θ s) := (rfl)

/-- Every entry of the softmax policy is positive. -/
theorem softmaxPolicy_pos (θ : S → A → ℝ) (s : S) (a : A) : 0 < softmaxPolicy θ s a :=
  softmax_pos (θ s) a

/-- When `A` is nonempty, the softmax policy is a policy. -/
theorem isPolicy_softmaxPolicy [Nonempty A] (θ : S → A → ℝ) : IsPolicy (softmaxPolicy θ) where
  nonneg s a := (softmaxPolicy_pos θ s a).le
  sum_eq_one s := sum_softmax (θ s)

/-- The softmax policy of the zero table is uniform. -/
theorem softmaxPolicy_zero : softmaxPolicy (0 : S → A → ℝ) = fun _ _ ↦ (Fintype.card A : ℝ)⁻¹ :=
  funext fun _ ↦ softmax_const 0

/-- Adding a function of the state alone to the scores does not change the softmax policy. -/
theorem softmaxPolicy_add_const (θ : S → A → ℝ) (c : S → ℝ) :
    softmaxPolicy (fun s a ↦ θ s a + c s) = softmaxPolicy θ :=
  funext fun s ↦ softmax_add_const (θ s) (c s)

section Derivative

variable [Finite S] [DecidableEq A]

/-- The softmax parametrization `θ ↦ π_θ` has at `θ` the derivative that applies, at each state
`s`, the softmax Jacobian at `θ s` to the row `h s` of the direction. -/
theorem hasFDerivAt_softmaxPolicy (θ : S → A → ℝ) :
    HasFDerivAt (softmaxPolicy : (S → A → ℝ) → S → A → ℝ)
      (ContinuousLinearMap.pi fun s ↦
        (LinearMap.toContinuousLinearMap (toLin' (softmaxJacobian (softmax (θ s))))).comp
          (ContinuousLinearMap.proj s)) θ := by
  have := Fintype.ofFinite S
  refine hasFDerivAt_pi'' fun s ↦ ?_
  simp only [softmaxPolicy_apply, ContinuousLinearMap.proj_pi]
  exact (hasFDerivAt_softmax (θ s)).comp θ (hasFDerivAt_apply s θ)

/-- The derivative of the softmax parametrization at `θ` in the direction `h` is, at each state
`s`, the softmax Jacobian at `θ s` applied to `h s`. -/
theorem fderiv_softmaxPolicy_apply (θ h : S → A → ℝ) (s : S) :
    fderiv ℝ softmaxPolicy θ h s = softmaxJacobian (softmax (θ s)) *ᵥ h s := by
  rw [(hasFDerivAt_softmaxPolicy θ).fderiv]
  simp

end Derivative

/-- The softmax parametrization is differentiable. -/
theorem differentiable_softmaxPolicy [Finite S] :
    Differentiable ℝ (softmaxPolicy : (S → A → ℝ) → S → A → ℝ) := by
  classical
  exact fun θ ↦ (hasFDerivAt_softmaxPolicy θ).differentiableAt

/-! ### The policy gradient theorem -/

variable [Fintype S] [DecidableEq S] {M : MDP S A} {γ : ℝ≥0}

/-- For `γ < 1`, the matrix `1 - γ P^{π_θ}` of a softmax policy is invertible. When `A` is empty,
`P^{π_θ}` is zero. -/
private theorem isUnit_one_sub_smul_transMatrix_softmaxPolicy (hγ : γ < 1) (θ : S → A → ℝ) :
    IsUnit (1 - (γ : ℝ) • M.transMatrix (softmaxPolicy θ)) := by
  cases isEmpty_or_nonempty A
  · have h0 : M.transMatrix (softmaxPolicy θ) = 0 := by
      ext s s'
      simp
    simp [h0]
  · exact isUnit_one_sub_smul_transMatrix hγ (isPolicy_softmaxPolicy θ)

/-- The softmax Jacobian centres the Q-function at its mean, which is the value: for `γ < 1`, the
`(J h)`-weighted sum of `Q^{π_θ} s`, with `J` the softmax Jacobian at `θ s`, is the
`h π_θ`-weighted sum of the advantage `A^{π_θ} s`. -/
private theorem sum_softmaxJacobian_mulVec_mul_policyQ [DecidableEq A] (hγ : γ < 1)
    (θ h : S → A → ℝ) (s : S) :
    ∑ a, (softmaxJacobian (softmax (θ s)) *ᵥ h s) a * M.policyQ γ (softmaxPolicy θ) s a =
      ∑ a, h s a * softmaxPolicy θ s a * M.advantage γ (softmaxPolicy θ) s a := by
  cases isEmpty_or_nonempty A
  · simp
  have hV := sum_mul_policyQ_eq_policyValue (M := M) hγ (isPolicy_softmaxPolicy θ) s
  simp only [softmaxPolicy_apply] at hV
  simp only [softmaxJacobian_mulVec, softmaxPolicy_apply, advantage_apply]
  generalize M.policyQ γ (softmaxPolicy θ) s = Q at hV ⊢
  generalize M.policyValue γ (softmaxPolicy θ) s = V at hV ⊢
  generalize softmax (θ s) = p at hV ⊢
  -- Both sides are `∑ a, p a * h s a * Q a - (p ⬝ᵥ h s) * V`, since `∑ a, p a * Q a = V`.
  have h1 : ∑ a, p a * (p ⬝ᵥ h s) * Q a = (p ⬝ᵥ h s) * V := by
    rw [← hV, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have h2 : ∑ a, h s a * p a * V = (p ⬝ᵥ h s) * V := by
    rw [← Finset.sum_mul, dotProduct]
    exact congrArg (· * V) (Finset.sum_congr rfl fun a _ ↦ mul_comm _ _)
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, h1, h2]
  exact congrArg (· - _) (Finset.sum_congr rfl fun a _ ↦ by ring)

/-- For `γ < 1`, the averaged value `θ ↦ V^{π_θ}(μ)` of softmax policies has at `θ` the
derivative of `θ ↦ V^θ(μ)` at `π_θ` composed with the derivative of the softmax
parametrization. -/
private theorem hasFDerivAt_objective_softmaxPolicy (hγ : γ < 1) (μ : S → ℝ)
    (θ : S → A → ℝ) :
    HasFDerivAt (fun θ ↦ M.objective γ μ (softmaxPolicy θ))
      ((fderiv ℝ (M.objective γ μ) (softmaxPolicy θ)).comp (fderiv ℝ softmaxPolicy θ)) θ :=
  ((differentiableAt_objective (isUnit_one_sub_smul_transMatrix_softmaxPolicy hγ θ)
    μ).hasFDerivAt).comp θ (differentiable_softmaxPolicy θ).hasFDerivAt

/-- For `γ < 1`, the averaged value `θ ↦ V^{π_θ}(μ)` of softmax policies is differentiable. -/
theorem differentiableAt_objective_softmaxPolicy (hγ : γ < 1) (μ : S → ℝ) (θ : S → A → ℝ) :
    DifferentiableAt ℝ (fun θ ↦ M.objective γ μ (softmaxPolicy θ)) θ :=
  (hasFDerivAt_objective_softmaxPolicy hγ μ θ).differentiableAt

/-- **The policy gradient theorem** for the softmax parametrization: for `γ < 1`, every weight
vector `μ` and every table of scores `θ`, the derivative of the averaged value
`θ ↦ V^{π_θ}(μ)` at `θ` in the direction `h` is
`∑ s, ∑ a, h s a * d^{π_θ}_μ s * π_θ (a | s) * A^{π_θ} s a / (1 - γ)`. So the partial derivative
of `V^{π_θ}(μ)` in the score `θ(s, a)` is `d^{π_θ}_μ(s) π_θ(a | s) A^{π_θ}(s, a) / (1 - γ)`. -/
theorem fderiv_objective_softmaxPolicy (hγ : γ < 1) (μ : S → ℝ) (θ h : S → A → ℝ) :
    fderiv ℝ (fun θ ↦ M.objective γ μ (softmaxPolicy θ)) θ h =
      ∑ s, ∑ a, h s a * M.visitation γ μ (softmaxPolicy θ) s * softmaxPolicy θ s a *
        M.advantage γ (softmaxPolicy θ) s a / (1 - γ) := by
  classical
  rw [(hasFDerivAt_objective_softmaxPolicy hγ μ θ).fderiv, ContinuousLinearMap.comp_apply,
    fderiv_objective (isUnit_one_sub_smul_transMatrix_softmaxPolicy hγ θ) hγ.ne μ]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  -- At each state, the visitation weight and `1 - γ` factor out of the sum over the actions.
  have key := sum_softmaxJacobian_mulVec_mul_policyQ (M := M) hγ θ h s
  simp only [fderiv_softmaxPolicy_apply]
  calc ∑ a, (softmaxJacobian (softmax (θ s)) *ᵥ h s) a * M.visitation γ μ (softmaxPolicy θ) s *
        M.policyQ γ (softmaxPolicy θ) s a / (1 - γ)
      = M.visitation γ μ (softmaxPolicy θ) s / (1 - γ) *
          ∑ a, (softmaxJacobian (softmax (θ s)) *ᵥ h s) a * M.policyQ γ (softmaxPolicy θ) s a := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
    _ = _ := by
        rw [key, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by ring

/-! ### The softmax gradient -/

variable [DecidableEq A]

variable (M) in
/-- The **softmax gradient** `∇_θ V^{π_θ}(μ)`: the vector, indexed by the state-action pairs, of the
partial derivatives `∂V^{π_θ}(μ) / ∂θ(s, a)` of the averaged value of softmax policies. Its
entries are computed by `TauCeti.MDP.softmaxGrad_apply`. -/
def softmaxGrad (γ : ℝ≥0) (μ : S → ℝ) (θ : S → A → ℝ) : S × A → ℝ :=
  fun i ↦ fderiv ℝ (fun θ ↦ M.objective γ μ (softmaxPolicy θ)) θ (Pi.single i.1 (Pi.single i.2 1))

/-- The softmax gradient is the vector of the partial derivatives of `θ ↦ V^{π_θ}(μ)`. -/
theorem softmaxGrad_def (μ : S → ℝ) (θ : S → A → ℝ) (i : S × A) :
    M.softmaxGrad γ μ θ i =
      fderiv ℝ (fun θ ↦ M.objective γ μ (softmaxPolicy θ)) θ (Pi.single i.1 (Pi.single i.2 1)) :=
  (rfl)

/-- The entries of the softmax gradient: for `γ < 1`,
`∂V^{π_θ}(μ) / ∂θ(s, a) = d^{π_θ}_μ s * π_θ (a | s) * A^{π_θ} s a / (1 - γ)`. -/
theorem softmaxGrad_apply (hγ : γ < 1) (μ : S → ℝ) (θ : S → A → ℝ) (s : S) (a : A) :
    M.softmaxGrad γ μ θ (s, a) =
      M.visitation γ μ (softmaxPolicy θ) s * softmaxPolicy θ s a *
        M.advantage γ (softmaxPolicy θ) s a / (1 - γ) := by
  rw [softmaxGrad_def, fderiv_objective_softmaxPolicy hγ, Finset.sum_eq_single s,
    Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · simp
  · intro s' _ hs'
    simp [hs']
  · simp

/-- For `γ < 1`, the derivative of `θ ↦ V^{π_θ}(μ)` in the direction `h` is the pairing of `h` with
the softmax gradient. -/
theorem fderiv_objective_softmaxPolicy_eq_sum_softmaxGrad (hγ : γ < 1) (μ : S → ℝ)
    (θ h : S → A → ℝ) :
    fderiv ℝ (fun θ ↦ M.objective γ μ (softmaxPolicy θ)) θ h =
      ∑ s, ∑ a, h s a * M.softmaxGrad γ μ θ (s, a) := by
  rw [fderiv_objective_softmaxPolicy hγ]
  simp only [softmaxGrad_apply hγ, mul_div_assoc, mul_assoc]

/-- For `γ < 1`, the partial derivatives of `θ ↦ V^{π_θ}(μ)` sum to zero over the actions at every
state, because adding a function of the state alone to `θ` does not change `π_θ`. -/
theorem sum_softmaxGrad (hγ : γ < 1) (μ : S → ℝ) (θ : S → A → ℝ) (s : S) :
    ∑ a, M.softmaxGrad γ μ θ (s, a) = 0 := by
  cases isEmpty_or_nonempty A
  · simp
  simp only [softmaxGrad_apply hγ, mul_assoc, ← Finset.sum_div, ← Finset.mul_sum,
    sum_mul_advantage_eq_zero hγ (isPolicy_softmaxPolicy θ) s, mul_zero, zero_div]

end TauCeti.MDP
