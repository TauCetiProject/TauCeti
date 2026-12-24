/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.CovariancePseudoInverse
public import TauCeti.Probability.MDP.PolicyGradient.MultiplicativeWeights
public import TauCeti.Probability.MDP.PolicyGradient.Softmax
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
action, which the softmax does not see; this is why the pseudoinverse may be any solution of the
normal equation at such states, and why nothing is claimed at the other states.

## Main definitions

* `TauCeti.MDP.softmaxScore θ s a`: the score `∇_θ log π_θ (a | s)`, indexed by `S × A`.
* `TauCeti.MDP.fisher γ μ θ`: the Fisher matrix `F_μ(θ)` of the softmax parametrization.
* `TauCeti.MDP.npgStep γ μ η θ`: the natural policy gradient step
  `θ + η F_μ(θ)† ∇_θ V^{π_θ}(μ)`.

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

## Implementation notes

For `μ ≥ 0` with `∑ s, μ s > 0`, the Fisher matrix is `∑ s, μ s` times the information matrix of
the score under the probability law on `S × A` with masses
`d^{π_θ}_μ s * π_θ (a | s) / ∑ s, μ s`. Its positive semidefiniteness is proved here directly, as a
nonnegative combination of the outer products of the scores, rather than through the
`L²`-valued information matrix `MeasureTheory.Measure.informationMatrix`.

## References

* S. M. Kakade, *A natural policy gradient*, Advances in Neural Information Processing Systems
  **14** (2001), Theorem 1.
* A. Agarwal, S. M. Kakade, J. D. Lee and G. Mahajan, *On the theory of policy gradient methods:
  optimality, approximation, and distribution shift*, J. Mach. Learn. Res. **22** (2021), no. 98,
  Lemma 15, equation (15) and Appendix C.3.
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

/-- The Fisher matrix is the score-weighted sum of the outer products of the scores. -/
theorem fisher_def (μ : S → ℝ) (θ : S → A → ℝ) :
    M.fisher γ μ θ = ∑ s, ∑ a, (M.visitation γ μ (softmaxPolicy θ) s * softmaxPolicy θ s a) •
      vecMulVec (softmaxScore θ s a) (softmaxScore θ s a) :=
  (rfl)

/-- The Fisher matrix is block diagonal over the states, with the block
`d^{π_θ}_μ s • softmaxJacobian (π_θ s)` at the state `s`. -/
theorem fisher_apply (μ : S → ℝ) (θ : S → A → ℝ) (s : S) (b : A) (s' : S) (b' : A) :
    M.fisher γ μ θ (s, b) (s', b') =
      if s = s' then
        M.visitation γ μ (softmaxPolicy θ) s * softmaxJacobian (softmaxPolicy θ s) b b'
      else 0 := by
  have : Nonempty A := ⟨b⟩
  rw [fisher_def, Matrix.sum_apply, Finset.sum_eq_single s (fun t _ ht ↦ ?_) (by simp)]
  · by_cases hs : s = s'
    · subst hs
      set π := softmaxPolicy θ s
      have h1 : ∑ a, π a = 1 := (isChannel_softmaxPolicy θ).sum_eq_one s
      -- The second moment of the centred indicators under `π` is the softmax Jacobian.
      have e (a : A) :
          π a * (((if a = b then 1 else 0) - π b) * ((if a = b' then 1 else 0) - π b')) =
          (if a = b then π b * ((if b = b' then 1 else 0) - π b') else 0) -
            π b * ((if a = b' then π a else 0) - π a * π b') := by
        by_cases hb : a = b <;> by_cases hb' : a = b' <;> subst_vars <;> simp [*] <;> ring
      simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, softmaxScore_apply,
        ↓reduceIte, smul_eq_mul, softmaxJacobian_apply]
      calc ∑ a, M.visitation γ μ (softmaxPolicy θ) s * π a *
            (((if a = b then 1 else 0) - π b) * ((if a = b' then 1 else 0) - π b'))
          = M.visitation γ μ (softmaxPolicy θ) s * ∑ a, π a *
              (((if a = b then 1 else 0) - π b) * ((if a = b' then 1 else 0) - π b')) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ ↦ by ring
        _ = _ := by
            simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
              ← Finset.mul_sum, ← Finset.sum_mul, h1]
            ring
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

/-- For `γ < 1` and `μ ≥ 0`, the Fisher matrix is positive semidefinite: it is a combination with
the nonnegative weights `d^{π_θ}_μ s * π_θ (a | s)` of the outer products of the scores. -/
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
is `TauCeti.MDP.softmaxGrad`, read back as a table of scores by `Function.curry`. -/
def npgStep (γ : ℝ≥0) (μ : S → ℝ) (η : ℝ) (θ : S → A → ℝ) : S → A → ℝ :=
  θ + η • Function.curry ((M.fisher γ μ θ).covariancePseudoInverse *ᵥ M.softmaxGrad γ μ θ)

/-- The entries of the natural policy gradient step. -/
theorem npgStep_apply (μ : S → ℝ) (η : ℝ) (θ : S → A → ℝ) (s : S) (a : A) :
    M.npgStep γ μ η θ s a =
      θ s a + η * ((M.fisher γ μ θ).covariancePseudoInverse *ᵥ M.softmaxGrad γ μ θ) (s, a) :=
  (rfl)

/-- **Natural policy gradient is multiplicative weights.** For `γ < 1`, `μ ≥ 0`, every step size
`η`, every `θ` and every state `s` with `d^{π_θ}_μ s > 0`, the softmax policy of one natural
policy gradient step is, at `s`, the multiplicative-weights step of `π_θ`: it multiplies
`π_θ (a | s)` by `exp (η A^{π_θ}(s, a) / (1 - γ))` and renormalizes.

The pseudoinverse solution `F† ∇V` of the normal equation differs from the scaled advantage, which
is a solution by compatibility, by a vector in the kernel of `F_μ(θ)`; at the state `s` it is
constant in the action, and the softmax does not see such constants. -/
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
    rw [npgStep_apply]
    change θ s a + η * x (s, a) = _
    rw [hx a, hw]
    ring
  rw [softmaxPolicy_apply, hstep, softmax_add_const, mwStep_def]
  simp only [softmaxPolicy_apply]
  exact (normalizeWeights_softmax_mul_exp (θ s) _).symm

end TauCeti.MDP
