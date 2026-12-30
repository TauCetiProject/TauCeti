/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.CovariancePseudoInverse
public import TauCeti.Probability.MDP.PolicyGradient.MultiplicativeWeights
public import TauCeti.Probability.MDP.PolicyGradient.Softmax
public import TauCeti.Probability.MDP.PolicyGradient.VisitationSupport
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Natural policy gradient for the softmax parametrization

The *natural policy gradient* preconditions the gradient of the averaged value
`θ ↦ V^{π_θ}(μ)` of softmax policies by the pseudoinverse of the *Fisher matrix*

`F_μ(θ) i j = ∑ s, d^{π_θ}_μ s * ∑ a, π_θ (a | s) * ∂_i log π_θ (a | s) * ∂_j log π_θ (a | s)`,

the second moment of the score `∇_θ log π_θ (a | s)` under the state-action weights
`d^{π_θ}_μ s * π_θ (a | s)`. One step with step size `η` is
`θ ↦ θ + η F_μ(θ)† ∇_θ V^{π_θ}(μ)`, with `F†` the Moore–Penrose pseudoinverse of the positive
semidefinite matrix `F` (`Matrix.covariancePseudoInverse`).

This file proves that, for the tabular softmax parametrization, the scaled advantage
`A^{π_θ} / (1 - γ)` solves the normal equation `F w = ∇_θ V^{π_θ}(μ)` (*compatibility*), and
deduces that at every state that the visitation vector charges, one natural policy gradient
step is the multiplicative-weights step `TauCeti.MDP.mwStep`: it multiplies `π_θ (a | s)` by
`exp (η A^{π_θ}(s, a) / (1 - γ))` and renormalizes.

The Fisher matrix is block diagonal over the states, with the block
`d^{π_θ}_μ s • softmaxJacobian (π_θ s)` at the state `s` (`TauCeti.MDP.fisher_apply`). At a state
with `d^{π_θ}_μ s > 0` the kernel of that block consists of the vectors that are constant in the
action, which the softmax does not see. At such states `F† ∇V` may therefore be replaced by any
solution of the normal equation without changing the resulting softmax policy. Nothing is claimed
at the other states.

The *natural policy gradient iterates* `θ_t` start at the zero table, whose softmax policy is
uniform. Assume a discount `γ < 1` and a nonnegative weight vector `ρ ≥ 0`. A softmax policy plays
every action, so its visitation vector charges every state that any policy's visitation vector
charges (`TauCeti.MDP.support_visitation_subset_support_visitation`), and these states form a set
that no action leaves after discounting (for `γ = 0` this is no condition). On that set the
softmax policies of the iterates are the iterates of the multiplicative-weights step from the
uniform policy, and the values there, hence the averaged values `V(ρ)`, are those of the
multiplicative-weights iterates.
The convergence rate of the multiplicative-weights iterates
(`TauCeti.MDP.objective_sub_objective_iterate_mwStep_uniform_le`, and
`TauCeti.MDP.objective_sub_objective_iterate_mwStep_le` from any positive policy) therefore applies
to natural policy gradient.

## Main definitions

* `TauCeti.MDP.softmaxScore θ s a`: the score `∇_θ log π_θ (a | s)`, indexed by `S × A`.
* `TauCeti.MDP.fisher γ μ θ`: the Fisher matrix `F_μ(θ)` of the softmax parametrization.
* `TauCeti.MDP.npgStep γ μ η θ`: the natural policy gradient step
  `θ + η F_μ(θ)† ∇_θ V^{π_θ}(μ)`.
* `TauCeti.MDP.npgIterate γ ρ η t`: the natural policy gradient iterates
  `θ_t = (npgStep γ ρ η)^[t] 0`.

## Main results

* `TauCeti.MDP.softmaxScore_apply`:
  `∂_{(s', b)} log π_θ (a | s) = 1[s' = s] (1[a = b] - π_θ (b | s))`.
* `TauCeti.MDP.fisher_apply`: the Fisher matrix is block diagonal with the blocks
  `d^{π_θ}_μ s • softmaxJacobian (π_θ s)`.
* `TauCeti.MDP.posSemidef_fisher`: for `γ < 1` and `μ ≥ 0`, the Fisher matrix is positive
  semidefinite.
* `TauCeti.MDP.fisher_mulVec_advantage`: **compatibility**: for `γ < 1`, the vector
  `(s, a) ↦ A^{π_θ}(s, a) / (1 - γ)` solves `F_μ(θ) w = ∇_θ V^{π_θ}(μ)`.
* `TauCeti.MDP.softmaxPolicy_npgStep`: **natural policy gradient is multiplicative weights**: for
  `γ < 1`, `μ ≥ 0` and a state `s` with `d^{π_θ}_μ s > 0`, the softmax policy of
  `npgStep γ μ η θ` at `s` is `mwStep γ η π_θ` at `s`.
* `TauCeti.MDP.softmaxPolicy_iterate_npgStep_eq_iterate_mwStep`: for `γ < 1`, `ρ ≥ 0`, an initial
  table `θ₀` and a state `s` charged by the visitation vector `d^σ_ρ` of some weight table `σ`, the
  softmax policy of `(npgStep γ ρ η)^[t] θ₀` at `s` is the `t`-th multiplicative-weights iterate of
  `π_{θ₀}` at `s`; `TauCeti.MDP.objective_softmaxPolicy_iterate_npgStep`: the two have the same
  `V(ρ)`.
* `TauCeti.MDP.softmaxPolicy_npgIterate_eq_iterate_mwStep`,
  `TauCeti.MDP.objective_softmaxPolicy_npgIterate`: the same for `npgIterate γ ρ η t`, started at
  the zero table, and the multiplicative-weights iterates of the uniform policy.
* `TauCeti.MDP.objective_sub_objective_softmaxPolicy_iterate_npgStep_le`: the convergence rate of
  natural policy gradient from an initial table `θ₀`: for `γ < 1`, `0 < η`, rewards in `[lo, hi]`,
  a policy `π'`, `ρ ≥ 0` and `T ≠ 0`, the gap `V^{π'}(ρ) - V^{π_T}(ρ)` is at most the
  `d^{π'}_ρ`-average of the divergence of `π'` from `π_{θ₀}`, divided by `η T`, plus
  `(∑ s, ρ s) (hi - lo) / ((1 - γ) ^ 2 T)`.
* `TauCeti.MDP.objective_sub_objective_softmaxPolicy_npgIterate_le`: **the convergence rate of
  natural policy gradient**: for `γ < 1`, `0 < η`, rewards in `[lo, hi]`, a policy `π'`, `ρ ≥ 0`
  and `T ≠ 0`, the softmax policy `π_T` of `npgIterate γ ρ η T` satisfies
  `V^{π'}(ρ) - V^{π_T}(ρ) ≤ (∑ s, ρ s) (log |A| / (η T) + (hi - lo) / ((1 - γ) ^ 2 T))`.
* `TauCeti.MDP.objective_sub_objective_softmaxPolicy_npgIterate_le_of_sum_eq_one`: for rewards in
  `[0, 1]` and `∑ s, ρ s = 1`, the rate reads
  `V^{π'}(ρ) - V^{π_T}(ρ) ≤ log |A| / (η T) + 1 / ((1 - γ) ^ 2 T)`.

## Implementation notes

For `γ < 1` and `μ ≥ 0` with `∑ s, μ s > 0`, the Fisher matrix is `∑ s, μ s` times the information
matrix of the score under the probability law on `S × A` with masses
`d^{π_θ}_μ s * π_θ (a | s) / ∑ s, μ s`. Its positive semidefiniteness is proved here directly, as a
nonnegative combination of the outer products of the scores, rather than through the
`L²`-valued information matrix `MeasureTheory.Measure.informationMatrix`.

## References

* S. M. Kakade, *A natural policy gradient*, Advances in Neural Information Processing Systems
  **14** (2001), Theorem 1.
* A. Agarwal, S. M. Kakade, J. D. Lee and G. Mahajan, *On the theory of policy gradient methods:
  optimality, approximation, and distribution shift*, J. Mach. Learn. Res. **22** (2021), no. 98,
  Lemma 15, equation (15) and Appendix C.3, and Theorem 16 (the rate, stated there for an optimal
  comparison policy).
-/

public section

noncomputable section

open Matrix
open scoped NNReal

namespace TauCeti.MDP

variable {S A : Type*} [Fintype A]

/-! ### The score of the softmax parametrization -/

section Score

variable [Finite S]

/-- The derivative of the log-probability `θ ↦ log π_θ (a | s)` of the softmax parametrization in
the direction `h` is `h s a - π_θ s ⬝ᵥ h s`, the centred direction at the state `s`. -/
theorem fderiv_log_softmaxPolicy_apply (θ h : S → A → ℝ) (s : S) (a : A) :
    fderiv ℝ (fun θ ↦ Real.log (softmaxPolicy θ s a)) θ h = h s a - softmaxPolicy θ s ⬝ᵥ h s := by
  classical
  have := Fintype.ofFinite S
  have hπ : HasFDerivAt (fun θ ↦ softmaxPolicy θ s a)
      ((ContinuousLinearMap.proj a).comp
        ((ContinuousLinearMap.proj s).comp (fderiv ℝ softmaxPolicy θ))) θ :=
    (hasFDerivAt_apply a _).comp θ
      ((hasFDerivAt_apply s _).comp θ (differentiable_softmaxPolicy θ).hasFDerivAt)
  rw [(hπ.log (by exact (softmaxPolicy_pos θ s a).ne')).fderiv]
  simp [fderiv_softmaxPolicy_apply, softmaxJacobian_mulVec, (softmax_pos (θ s) a).ne']

variable [DecidableEq S] [DecidableEq A]

/-- The **score** `∇_θ log π_θ (a | s)` of the softmax parametrization: the vector, indexed by the
state-action pairs, of the partial derivatives of `θ ↦ log π_θ (a | s)`. Its entries are computed
by `TauCeti.MDP.softmaxScore_apply`. -/
def softmaxScore (θ : S → A → ℝ) (s : S) (a : A) : S × A → ℝ :=
  fun i ↦ fderiv ℝ (fun θ ↦ Real.log (softmaxPolicy θ s a)) θ (Pi.single i.1 (Pi.single i.2 1))

omit [Finite S] in
/-- The score is the vector of the partial derivatives of `θ ↦ log π_θ (a | s)`. -/
theorem softmaxScore_def (θ : S → A → ℝ) (s : S) (a : A) (i : S × A) :
    softmaxScore θ s a i =
      fderiv ℝ (fun θ ↦ Real.log (softmaxPolicy θ s a)) θ (Pi.single i.1 (Pi.single i.2 1)) :=
  (rfl)

/-- The entries of the score:
`∂_{(s', b)} log π_θ (a | s) = 1[s' = s] (1[a = b] - π_θ (b | s))`. -/
@[simp]
theorem softmaxScore_apply (θ : S → A → ℝ) (s : S) (a : A) (s' : S) (b : A) :
    softmaxScore θ s a (s', b) =
      if s = s' then (if a = b then 1 else 0) - softmaxPolicy θ s b else 0 := by
  rw [softmaxScore_def, fderiv_log_softmaxPolicy_apply]
  by_cases hs : s = s'
  · subst hs
    by_cases hab : a = b
    · subst hab
      simp [dotProduct_single]
    · simp [dotProduct_single, hab]
  · simp [hs]

end Score

variable [Fintype S] [DecidableEq S] [DecidableEq A]

/-! ### The Fisher matrix -/

variable {M : MDP S A} {γ : ℝ≥0}

variable (M) in
/-- The **Fisher matrix** `F_μ(θ)` of the softmax parametrization: the second moment
`∑ s, ∑ a, d^{π_θ}_μ s * π_θ (a | s) * ∂_i log π_θ (a | s) * ∂_j log π_θ (a | s)` of the score
under the state-action weights `d^{π_θ}_μ s * π_θ (a | s)`. It is block diagonal over the states
(`TauCeti.MDP.fisher_apply`) and, for `γ < 1` and `μ ≥ 0`, positive semidefinite
(`TauCeti.MDP.posSemidef_fisher`). -/
def fisher (γ : ℝ≥0) (μ : S → ℝ) (θ : S → A → ℝ) : Matrix (S × A) (S × A) ℝ :=
  ∑ s, ∑ a, (M.visitation γ μ (softmaxPolicy θ) s * softmaxPolicy θ s a) •
    vecMulVec (softmaxScore θ s a) (softmaxScore θ s a)

/-- The Fisher matrix is the sum of the outer products of the scores, weighted by the state-action
weights `d^{π_θ}_μ s * π_θ (a | s)`. -/
theorem fisher_def (μ : S → ℝ) (θ : S → A → ℝ) :
    M.fisher γ μ θ = ∑ s, ∑ a, (M.visitation γ μ (softmaxPolicy θ) s * softmaxPolicy θ s a) •
      vecMulVec (softmaxScore θ s a) (softmaxScore θ s a) :=
  (rfl)

/-- The Fisher matrix is block diagonal over the states, with the block
`d^{π_θ}_μ s • softmaxJacobian (π_θ s)` at the state `s`. -/
@[simp]
theorem fisher_apply (μ : S → ℝ) (θ : S → A → ℝ) (s : S) (b : A) (s' : S) (b' : A) :
    M.fisher γ μ θ (s, b) (s', b') =
      if s = s' then
        M.visitation γ μ (softmaxPolicy θ) s * softmaxJacobian (softmaxPolicy θ s) b b'
      else 0 := by
  have : Nonempty A := ⟨b⟩
  rw [fisher_def, Matrix.sum_apply, Finset.sum_eq_single s (fun t _ ht ↦ ?_) (by simp)]
  · by_cases hs : s = s'
    · subst hs
      simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, softmaxScore_apply,
        ↓reduceIte, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      rw [sum_mul_ite_sub_mul_ite_sub_eq_softmaxJacobian
        ((isChannel_softmaxPolicy θ).sum_eq_one s)]
    · simp [Matrix.sum_apply, vecMulVec_apply, softmaxScore_apply, hs]
  · simp [Matrix.sum_apply, vecMulVec_apply, softmaxScore_apply, ht]

/-- The Fisher matrix acts state by state: at `(s, b)`, the vector `F_μ(θ) *ᵥ w` is
`d^{π_θ}_μ s` times the softmax Jacobian of `π_θ s` applied to the row `a ↦ w (s, a)`. -/
theorem fisher_mulVec_apply (μ : S → ℝ) (θ : S → A → ℝ) (w : S × A → ℝ) (s : S) (b : A) :
    (M.fisher γ μ θ *ᵥ w) (s, b) =
      M.visitation γ μ (softmaxPolicy θ) s *
        (softmaxJacobian (softmaxPolicy θ s) *ᵥ fun a ↦ w (s, a)) b := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_eq_single s fun t ht ↦ ?_]
  · simp [fisher_apply, mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  · simp [fisher_apply, Ne.symm ht]

/-- For `γ < 1` and `μ ≥ 0`, the Fisher matrix is positive semidefinite. -/
theorem posSemidef_fisher (hγ : γ < 1) {μ : S → ℝ} (hμ : 0 ≤ μ) (θ : S → A → ℝ) :
    (M.fisher γ μ θ).PosSemidef := by
  cases isEmpty_or_nonempty A
  · simp [fisher_def, PosSemidef.zero]
  rw [fisher_def]
  refine posSemidef_sum _ fun s _ ↦ posSemidef_sum _ fun a _ ↦ ?_
  refine PosSemidef.smul ?_
    (mul_nonneg (visitation_nonneg hγ (isChannel_softmaxPolicy θ) hμ s)
      (softmaxPolicy_pos θ s a).le)
  simpa using posSemidef_vecMulVec_self_star (softmaxScore θ s a)

/-- **Compatibility** of the softmax parametrization: for `γ < 1`, every `μ` and every `θ`, the
scaled advantage `(s, a) ↦ A^{π_θ}(s, a) / (1 - γ)` solves the normal equation
`F_μ(θ) w = ∇_θ V^{π_θ}(μ)` of natural policy gradient. -/
theorem fisher_mulVec_advantage (hγ : γ < 1) (μ : S → ℝ) (θ : S → A → ℝ) :
    M.fisher γ μ θ *ᵥ (fun i ↦ M.advantage γ (softmaxPolicy θ) i.1 i.2 / (1 - γ)) =
      M.softmaxGrad γ μ θ := by
  ext ⟨s, b⟩
  have : Nonempty A := ⟨b⟩
  have h0 : softmaxPolicy θ s ⬝ᵥ (fun a ↦ M.advantage γ (softmaxPolicy θ) s a / (1 - γ)) = 0 := by
    simp only [dotProduct, mul_div_assoc', ← Finset.sum_div,
      sum_mul_advantage_eq_zero hγ (isChannel_softmaxPolicy θ) s, zero_div]
  rw [fisher_mulVec_apply, softmaxJacobian_mulVec, h0, softmaxGrad_apply hγ]
  ring

/-! ### The natural policy gradient step -/

variable (M) in
/-- The **natural policy gradient step** `θ + η F_μ(θ)† ∇_θ V^{π_θ}(μ)` with step size `η`, where
`F†` is the pseudoinverse `Matrix.covariancePseudoInverse` of the Fisher matrix and the gradient
is `TauCeti.MDP.softmaxGrad`, read back as a table of scores by `Function.curry`. When the Fisher
matrix is positive semidefinite, for instance for `γ < 1` and `μ ≥ 0`
(`TauCeti.MDP.posSemidef_fisher`), `F†` is its Moore–Penrose pseudoinverse; otherwise `F†` is zero
and the step returns `θ`. -/
def npgStep (γ : ℝ≥0) (μ : S → ℝ) (η : ℝ) (θ : S → A → ℝ) : S → A → ℝ :=
  θ + η • Function.curry ((M.fisher γ μ θ).covariancePseudoInverse *ᵥ M.softmaxGrad γ μ θ)

/-- The entries of the natural policy gradient step. -/
@[simp]
theorem npgStep_apply (μ : S → ℝ) (η : ℝ) (θ : S → A → ℝ) (s : S) (a : A) :
    M.npgStep γ μ η θ s a =
      θ s a + η * ((M.fisher γ μ θ).covariancePseudoInverse *ᵥ M.softmaxGrad γ μ θ) (s, a) :=
  (rfl)

/-- **Natural policy gradient is multiplicative weights.** For `γ < 1`, `μ ≥ 0`, every step size
`η`, every `θ` and every state `s` with `d^{π_θ}_μ s > 0`, the softmax policy of one natural
policy gradient step is, at `s`, the multiplicative-weights step of `π_θ`: it multiplies
`π_θ (a | s)` by `exp (η A^{π_θ}(s, a) / (1 - γ))` and renormalizes. -/
theorem softmaxPolicy_npgStep (hγ : γ < 1) {μ : S → ℝ} (hμ : 0 ≤ μ) (η : ℝ) (θ : S → A → ℝ)
    {s : S} (hs : 0 < M.visitation γ μ (softmaxPolicy θ) s) :
    softmaxPolicy (M.npgStep γ μ η θ) s = M.mwStep γ η (softmaxPolicy θ) s := by
  set w : S × A → ℝ := fun i ↦ M.advantage γ (softmaxPolicy θ) i.1 i.2 / (1 - γ) with hw
  set x := (M.fisher γ μ θ).covariancePseudoInverse *ᵥ M.softmaxGrad γ μ θ with hx_def
  -- The pseudoinverse solution solves the normal equation, like the scaled advantage.
  have hFx : M.fisher γ μ θ *ᵥ x = M.fisher γ μ θ *ᵥ w := by
    rw [hx_def, ← fisher_mulVec_advantage hγ μ θ, mulVec_mulVec, mulVec_mulVec,
      mul_covariancePseudoInverse_mul (posSemidef_fisher hγ hμ θ)]
  -- So, at the state `s`, the two solutions differ by a constant in the action.
  set c := softmaxPolicy θ s ⬝ᵥ (fun b ↦ x (s, b)) - softmaxPolicy θ s ⬝ᵥ (fun b ↦ w (s, b))
  have hx (a : A) : x (s, a) = w (s, a) + c := by
    have h := congrFun hFx (s, a)
    rw [fisher_mulVec_apply, fisher_mulVec_apply, mul_right_inj' hs.ne', softmaxJacobian_mulVec,
      softmaxJacobian_mulVec, mul_right_inj' (softmaxPolicy_pos θ s a).ne'] at h
    linarith
  have hstep : M.npgStep γ μ η θ s =
      fun a ↦ (θ s a + η * M.advantage γ (softmaxPolicy θ) s a / (1 - γ)) + η * c := by
    funext a
    rw [npgStep_apply, ← hx_def, hx a, hw]
    ring
  rw [softmaxPolicy_apply, hstep, softmax_add_const, mwStep_def]
  simp only [softmaxPolicy_apply]
  exact (normalizeWeights_softmax_mul_exp (θ s) _).symm

/-! ### The natural policy gradient iterates and their rate -/

variable (M) in
/-- The **natural policy gradient iterates** `θ_t = (npgStep γ ρ η)^[t] 0` with step size `η` and
weight vector `ρ`, started at the zero table, whose softmax policy is uniform. -/
def npgIterate (γ : ℝ≥0) (ρ : S → ℝ) (η : ℝ) (t : ℕ) : S → A → ℝ :=
  (M.npgStep γ ρ η)^[t] 0

/-- The natural policy gradient iterates are the iterates of `TauCeti.MDP.npgStep` from the zero
table. -/
theorem npgIterate_def (ρ : S → ℝ) (η : ℝ) (t : ℕ) :
    M.npgIterate γ ρ η t = (M.npgStep γ ρ η)^[t] 0 :=
  (rfl)

/-- The natural policy gradient iterates start at the zero table. -/
@[simp]
theorem npgIterate_zero (ρ : S → ℝ) (η : ℝ) : M.npgIterate γ ρ η 0 = 0 :=
  (rfl)

/-- Each natural policy gradient iterate is one natural policy gradient step from the previous
one. -/
theorem npgIterate_succ (ρ : S → ℝ) (η : ℝ) (t : ℕ) :
    M.npgIterate γ ρ η (t + 1) = M.npgStep γ ρ η (M.npgIterate γ ρ η t) :=
  Function.iterate_succ_apply' _ _ _

/-- **Natural policy gradient is multiplicative weights along the iterates**, at the states that
matter: for `γ < 1`, `ρ ≥ 0`, every step size `η`, every initial table `θ₀` and every state `s`
charged by the visitation vector `d^σ_ρ` of some weight table `σ`, the softmax policy of the
`t`-th natural policy gradient iterate from `θ₀` is, at `s`, the `t`-th iterate of the
multiplicative-weights step from the softmax policy of `θ₀`. -/
theorem softmaxPolicy_iterate_npgStep_eq_iterate_mwStep (hγ : γ < 1) {ρ : S → ℝ} (hρ : 0 ≤ ρ)
    (η : ℝ) (θ₀ : S → A → ℝ) {σ : S → A → ℝ} {s : S} (hs : M.visitation γ ρ σ s ≠ 0) (t : ℕ) :
    softmaxPolicy ((M.npgStep γ ρ η)^[t] θ₀) s = (M.mwStep γ η)^[t] (softmaxPolicy θ₀) s := by
  cases isEmpty_or_nonempty A
  · exact funext isEmptyElim
  set u := softmaxPolicy θ₀
  have hu : IsChannel u := isChannel_softmaxPolicy θ₀
  have hupos : ∀ s a, 0 < u s a := softmaxPolicy_pos θ₀
  -- The states charged by the visitation vector of `u` form a set `R` that no action leaves after
  -- discounting (for `γ = 0` this is no condition), and every softmax policy charges each of them.
  set R := Function.support (M.visitation γ ρ u)
  have hR : ∀ s ∈ R, ∀ a, ∀ s' ∉ R, (γ : ℝ) * (M.trans s a s').toReal = 0 :=
    fun s hs a s' hs' ↦ mul_trans_eq_zero_of_visitation_eq_zero hγ hu hρ hs
      (Function.notMem_support.1 hs') (hupos s a)
  have hpos (θ : S → A → ℝ) {s : S} (hs : s ∈ R) : 0 < M.visitation γ ρ (softmaxPolicy θ) s :=
    (visitation_nonneg hγ (isChannel_softmaxPolicy θ) hρ s).lt_of_ne' <|
      support_visitation_subset_support_visitation hγ (isChannel_softmaxPolicy θ) hρ
        (fun s _ a _ ↦ (softmaxPolicy_pos θ s a).ne') hs
  -- By induction, the two sequences of policies agree on `R`.
  have key (t : ℕ) :
      Set.EqOn (softmaxPolicy ((M.npgStep γ ρ η)^[t] θ₀)) ((M.mwStep γ η)^[t] u) R := by
    induction t with
    | zero => intro s _; rw [Function.iterate_zero_apply, Function.iterate_zero_apply]
    | succ t ih =>
      intro s hs
      rw [Function.iterate_succ_apply', softmaxPolicy_npgStep hγ hρ η _ (hpos _ hs),
        Function.iterate_succ_apply', mwStep_def, mwStep_def, ih hs,
        advantage_eq_of_eqOn hγ (isChannel_softmaxPolicy _) (isChannel_iterate_mwStep hu γ η t)
          hR ih hs]
  exact key t (support_visitation_subset_support_visitation hγ hu hρ
    (fun s _ a _ ↦ (hupos s a).ne') hs)

/-- For `γ < 1`, `ρ ≥ 0` and every initial table `θ₀`, the softmax policy of the `t`-th natural
policy gradient iterate from `θ₀` has the averaged value `V(ρ)` of the `t`-th iterate of the
multiplicative-weights step from the softmax policy of `θ₀`. -/
theorem objective_softmaxPolicy_iterate_npgStep (hγ : γ < 1) {ρ : S → ℝ} (hρ : 0 ≤ ρ) (η : ℝ)
    (θ₀ : S → A → ℝ) (t : ℕ) :
    M.objective γ ρ (softmaxPolicy ((M.npgStep γ ρ η)^[t] θ₀)) =
      M.objective γ ρ ((M.mwStep γ η)^[t] (softmaxPolicy θ₀)) := by
  cases isEmpty_or_nonempty A
  · exact congrArg _ (funext fun _ ↦ funext isEmptyElim)
  exact objective_eq_of_eqOn hγ (isChannel_softmaxPolicy _)
    (isChannel_iterate_mwStep (isChannel_softmaxPolicy θ₀) γ η t) ρ
    fun _ hs ↦ softmaxPolicy_iterate_npgStep_eq_iterate_mwStep hγ hρ η θ₀ hs t

/-- **The natural policy gradient iterates are the multiplicative-weights iterates** at the states
that matter: for `γ < 1`, `ρ ≥ 0`, every step size `η` and every state `s` charged by the visitation
vector `d^σ_ρ` of some weight table `σ`, the softmax policy of the natural policy gradient iterate
`θ_t` is, at `s`, the `t`-th iterate of the multiplicative-weights step from the uniform policy. -/
theorem softmaxPolicy_npgIterate_eq_iterate_mwStep (hγ : γ < 1) {ρ : S → ℝ} (hρ : 0 ≤ ρ) (η : ℝ)
    {σ : S → A → ℝ} {s : S} (hs : M.visitation γ ρ σ s ≠ 0) (t : ℕ) :
    softmaxPolicy (M.npgIterate γ ρ η t) s =
      (M.mwStep γ η)^[t] (fun _ _ ↦ (Fintype.card A : ℝ)⁻¹) s := by
  rw [npgIterate_def, ← softmaxPolicy_zero]
  exact softmaxPolicy_iterate_npgStep_eq_iterate_mwStep hγ hρ η 0 hs t

/-- For `γ < 1` and `ρ ≥ 0`, the softmax policy of the natural policy gradient iterate `θ_t` has the
averaged value `V(ρ)` of the `t`-th iterate of the multiplicative-weights step from the uniform
policy. -/
theorem objective_softmaxPolicy_npgIterate (hγ : γ < 1) {ρ : S → ℝ} (hρ : 0 ≤ ρ) (η : ℝ)
    (t : ℕ) :
    M.objective γ ρ (softmaxPolicy (M.npgIterate γ ρ η t)) =
      M.objective γ ρ ((M.mwStep γ η)^[t] fun _ _ ↦ (Fintype.card A : ℝ)⁻¹) := by
  rw [npgIterate_def, ← softmaxPolicy_zero]
  exact objective_softmaxPolicy_iterate_npgStep hγ hρ η 0 t

/-- The **convergence rate of natural policy gradient from any initial table** `θ₀`: for `γ < 1`, a
step size `0 < η`, rewards in `[lo, hi]`, a policy `π'`, a nonnegative weight vector `ρ` and
`T ≠ 0`, the softmax policy `π_T` of `(npgStep γ ρ η)^[T] θ₀` satisfies
`V^{π'}(ρ) - V^{π_T}(ρ) ≤ (∑ s, d^{π'}_ρ s ∑ a, π' s a log (π' s a / π_{θ₀} s a)) / (η T) +
(∑ s, ρ s) (hi - lo) / ((1 - γ) ^ 2 T)`. -/
theorem objective_sub_objective_softmaxPolicy_iterate_npgStep_le (hγ : γ < 1) {η : ℝ}
    (hη : 0 < η) {π' : S → A → ℝ} (hπ' : IsChannel π') {ρ : S → ℝ} (hρ : 0 ≤ ρ) {lo hi : ℝ}
    (hlo : ∀ s a, lo ≤ M.reward s a) (hhi : ∀ s a, M.reward s a ≤ hi) (θ₀ : S → A → ℝ) {T : ℕ}
    (hT : T ≠ 0) :
    M.objective γ ρ π' - M.objective γ ρ (softmaxPolicy ((M.npgStep γ ρ η)^[T] θ₀)) ≤
      (∑ s, M.visitation γ ρ π' s *
          ∑ a, π' s a * Real.log (π' s a / softmaxPolicy θ₀ s a)) / (η * T) +
        (∑ s, ρ s) * (hi - lo) / ((1 - γ) ^ 2 * T) := by
  cases isEmpty_or_nonempty S
  · simp [objective_def]
  obtain ⟨s₀⟩ := ‹Nonempty S›
  -- A policy on a nonempty state space needs an action.
  have : Nonempty A := by
    by_contra h
    have := hπ'.sum_eq_one s₀
    simp [not_nonempty_iff.1 h] at this
  rw [objective_softmaxPolicy_iterate_npgStep hγ hρ η θ₀ T]
  exact objective_sub_objective_iterate_mwStep_le hγ hη (isChannel_softmaxPolicy θ₀)
    (softmaxPolicy_pos θ₀) hπ' hρ hlo hhi hT

/-- The **convergence rate of natural policy gradient**: let `π_t` be the softmax policies of the
natural policy gradient iterates started at the zero table. For `γ < 1`, a step size `0 < η`,
rewards in `[lo, hi]`, a policy `π'`, a nonnegative weight vector `ρ` and `T ≠ 0`,
`V^{π'}(ρ) - V^{π_T}(ρ) ≤ (∑ s, ρ s) (log |A| / (η T) + (hi - lo) / ((1 - γ) ^ 2 T))`. -/
theorem objective_sub_objective_softmaxPolicy_npgIterate_le (hγ : γ < 1) {η : ℝ} (hη : 0 < η)
    {π' : S → A → ℝ} (hπ' : IsChannel π') {ρ : S → ℝ} (hρ : 0 ≤ ρ) {lo hi : ℝ}
    (hlo : ∀ s a, lo ≤ M.reward s a) (hhi : ∀ s a, M.reward s a ≤ hi) {T : ℕ} (hT : T ≠ 0) :
    M.objective γ ρ π' - M.objective γ ρ (softmaxPolicy (M.npgIterate γ ρ η T)) ≤
      (∑ s, ρ s) * (Real.log (Fintype.card A) / (η * T) + (hi - lo) / ((1 - γ) ^ 2 * T)) := by
  rw [objective_softmaxPolicy_npgIterate hγ hρ η T]
  exact objective_sub_objective_iterate_mwStep_uniform_le hγ hη hπ' hρ hlo hhi hT

/-- The **convergence rate of natural policy gradient** for rewards in `[0, 1]` and a probability
vector `ρ`: for `γ < 1`, a step size `0 < η`, every policy `π'` and `T ≠ 0`, the softmax policy
`π_T` of the natural policy gradient iterate satisfies
`V^{π'}(ρ) - V^{π_T}(ρ) ≤ log |A| / (η T) + 1 / ((1 - γ) ^ 2 T)`, with no dependence on the number
of states or on `ρ`. -/
theorem objective_sub_objective_softmaxPolicy_npgIterate_le_of_sum_eq_one (hγ : γ < 1) {η : ℝ}
    (hη : 0 < η) {π' : S → A → ℝ} (hπ' : IsChannel π') {ρ : S → ℝ} (hρ : 0 ≤ ρ)
    (hρ₁ : ∑ s, ρ s = 1) (h₀ : ∀ s a, 0 ≤ M.reward s a) (h₁ : ∀ s a, M.reward s a ≤ 1) {T : ℕ}
    (hT : T ≠ 0) :
    M.objective γ ρ π' - M.objective γ ρ (softmaxPolicy (M.npgIterate γ ρ η T)) ≤
      Real.log (Fintype.card A) / (η * T) + 1 / ((1 - γ) ^ 2 * T) := by
  simpa [hρ₁] using objective_sub_objective_softmaxPolicy_npgIterate_le hγ hη hπ' hρ h₀ h₁ hT

end TauCeti.MDP
