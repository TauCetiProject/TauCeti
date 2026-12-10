/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Softmax.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Self-attention and the covariance form of its derivative

Dot-product self-attention sends a sequence of tokens, the rows `x_j` of `X : n → d → ℝ`, to the
rows `Σ_j P_ij x_jᵀ B`, where `B : Matrix d e ℝ` is a value matrix and the weights
`P_i· = softmax (j ↦ x_iᵀ A x_j)` are the softmax of the scores of a bilinear form
`A : Matrix d d ℝ`. With query and key matrices `W_Q`, `W_K` the form is `A = W_Q W_Kᵀ / √k`.

The derivative of self-attention has a covariance form: in row `i` and direction `H` (rows `h_j`)
it is the row vector `(Σ_j P_ij h_jᵀ + h_iᵀ A Cov_i + Σ_j P_ij (x_iᵀ A h_j) (x_j - μ_i)ᵀ) B`,
where `μ_i = Σ_j P_ij x_j` is the mean of the tokens under the weights of row `i` and
`Cov_i = Σ_j P_ij x_j x_jᵀ - μ_i μ_iᵀ` is their covariance matrix. The covariance term can grow
quadratically with the size of the tokens: for `N` tokens with rows `x_0 = 0`, `x_1 = r u` and
`x_j = 0` otherwise (the family of roadmap target 2.3), the weights of row `0` are uniform and
`Cov_0 = r² (N - 1) / N² u uᵀ`. This is the mechanism behind the failure of the Lipschitz property
of dot-product self-attention when there are at least two tokens and `A` and `B` are nonzero.

## Main definitions

* `TauCeti.selfAttentionProbs`: the weights `P_i· = softmax (j ↦ x_iᵀ A x_j)`.
* `TauCeti.attentionMean`: the weighted mean `μ_i = Σ_j P_ij x_j` of the tokens.
* `TauCeti.selfAttention`: self-attention, row `i` being `μ_iᵀ B = Σ_j P_ij x_jᵀ B`.
* `TauCeti.attentionCovariance`: the covariance `Σ_j P_ij x_j x_jᵀ - μ_i μ_iᵀ`.

## Main results

* `TauCeti.vecMul_attentionCovariance`: `uᵀ Cov_i = Σ_j P_ij (uᵀ x_j) (x_j - μ_i)ᵀ`.
* `TauCeti.fderiv_attentionMean_apply`, `TauCeti.fderiv_selfAttention_apply`: the derivative of
  the weighted mean and of self-attention, in covariance form.

## References

* H. Kim, G. Papamakarios and A. Mnih, *The Lipschitz constant of self-attention*, ICML 2021,
  arXiv:2006.04710, Appendix C, equations (12) and (13). There the softmax argument is
  `x_jᵀ A x_i`, so their `A` is the transpose of the `A` here, and the values are `X` itself,
  the case `B = 1` (`TauCeti.selfAttention_one`).
-/

public section

noncomputable section

namespace TauCeti

open Matrix

variable {n d e : Type*} [Fintype n] [Fintype d]

/-! ### Definitions -/

/-- The weights of dot-product self-attention: row `i` is the softmax of the scores
`j ↦ x_iᵀ A x_j` of the rows `x_j` of `X` under the bilinear form `A`. -/
def selfAttentionProbs (A : Matrix d d ℝ) (X : n → d → ℝ) (i : n) : n → ℝ :=
  softmax fun j ↦ X i ⬝ᵥ A *ᵥ X j

/-- The mean `μ_i = Σ_j P_ij x_j` of the rows of `X` under the self-attention weights of
row `i`. -/
def attentionMean (A : Matrix d d ℝ) (X : n → d → ℝ) (i : n) : d → ℝ :=
  ∑ j, selfAttentionProbs A X i j • X j

/-- Dot-product self-attention with bilinear form `A` and value matrix `B`: row `i` is
`μ_iᵀ B = Σ_j P_ij x_jᵀ B`. -/
def selfAttention (A : Matrix d d ℝ) (B : Matrix d e ℝ) (X : n → d → ℝ) (i : n) : e → ℝ :=
  attentionMean A X i ᵥ* B

/-- The covariance matrix `Σ_j P_ij x_j x_jᵀ - μ_i μ_iᵀ` of the rows of `X` under the
self-attention weights of row `i`. -/
def attentionCovariance (A : Matrix d d ℝ) (X : n → d → ℝ) (i : n) : Matrix d d ℝ :=
  ∑ j, selfAttentionProbs A X i j • vecMulVec (X j) (X j) -
    vecMulVec (attentionMean A X i) (attentionMean A X i)

/-! ### Basic API -/

section Basic

variable (A : Matrix d d ℝ) (X : n → d → ℝ) (i : n)

/-- The self-attention weights are the softmax of the scores `x_iᵀ A x_j`. -/
theorem selfAttentionProbs_def :
    selfAttentionProbs A X i = softmax fun j ↦ X i ⬝ᵥ A *ᵥ X j := by
  rw [selfAttentionProbs.eq_def]

/-- Every self-attention weight is positive. -/
theorem selfAttentionProbs_pos (j : n) : 0 < selfAttentionProbs A X i j := by
  rw [selfAttentionProbs_def]
  exact softmax_pos _ j

/-- The self-attention weights of each row sum to one. -/
@[simp]
theorem sum_selfAttentionProbs : ∑ j, selfAttentionProbs A X i j = 1 := by
  have : Nonempty n := ⟨i⟩
  rw [selfAttentionProbs_def, sum_softmax]

/-- The weighted mean of the tokens is `Σ_j P_ij x_j`. -/
theorem attentionMean_def : attentionMean A X i = ∑ j, selfAttentionProbs A X i j • X j := by
  rw [attentionMean.eq_def]

/-- Row `i` of self-attention is `μ_iᵀ B`. -/
theorem selfAttention_def (B : Matrix d e ℝ) :
    selfAttention A B X i = attentionMean A X i ᵥ* B := by
  rw [selfAttention.eq_def]

/-- Row `i` of self-attention is `Σ_j P_ij x_jᵀ B`. -/
theorem selfAttention_apply (B : Matrix d e ℝ) :
    selfAttention A B X i = ∑ j, selfAttentionProbs A X i j • (X j ᵥ* B) := by
  simp only [selfAttention_def, attentionMean_def, sum_vecMul, smul_vecMul]

/-- With the identity as value matrix, self-attention is the weighted mean of the tokens. -/
@[simp]
theorem selfAttention_one [DecidableEq d] :
    selfAttention A (1 : Matrix d d ℝ) X = attentionMean A X := by
  funext i
  rw [selfAttention_def, vecMul_one]

/-- The covariance matrix of the tokens is `Σ_j P_ij x_j x_jᵀ - μ_i μ_iᵀ`. -/
theorem attentionCovariance_def :
    attentionCovariance A X i = ∑ j, selfAttentionProbs A X i j • vecMulVec (X j) (X j) -
      vecMulVec (attentionMean A X i) (attentionMean A X i) := by
  rw [attentionCovariance.eq_def]

/-- The entries of the covariance matrix: `Cov_i a b = Σ_j P_ij x_ja x_jb - μ_ia μ_ib`. -/
theorem attentionCovariance_apply (a b : d) :
    attentionCovariance A X i a b = ∑ j, selfAttentionProbs A X i j * X j a * X j b -
      attentionMean A X i a * attentionMean A X i b := by
  simp [attentionCovariance_def, Matrix.sum_apply, vecMulVec_apply, mul_assoc]

/-- The covariance matrix applied to a row vector `u`:
`uᵀ Cov_i = Σ_j P_ij (uᵀ x_j) (x_j - μ_i)ᵀ`. -/
theorem vecMul_attentionCovariance (u : d → ℝ) :
    u ᵥ* attentionCovariance A X i =
      ∑ j, (selfAttentionProbs A X i j * (u ⬝ᵥ X j)) • (X j - attentionMean A X i) := by
  simp only [attentionCovariance_def, vecMul_sub, vecMul_sum, vecMul_smul, vecMul_vecMulVec,
    smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul]
  congr 2
  rw [attentionMean_def, dotProduct_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [dotProduct_smul, smul_eq_mul, mul_comm]

end Basic

/-! ### The derivative -/

section Deriv

omit [Fintype d] in
/-- Weighting vectors by the coordinates of `J w`, with `J = softmaxJacobian p`, centres them:
`Σ_j (J w)_j x_j = Σ_j p_j w_j (x_j - Σ_l p_l x_l)`. -/
private theorem sum_softmaxJacobian_mulVec_smul [DecidableEq n] (p w : n → ℝ) (x : n → d → ℝ) :
    ∑ j, (softmaxJacobian p *ᵥ w) j • x j = ∑ j, (p j * w j) • (x j - ∑ l, p l • x l) := by
  simp only [softmaxJacobian_mulVec, dotProduct, mul_sub, sub_smul, smul_sub,
    Finset.sum_sub_distrib]
  congr 1
  rw [← Finset.sum_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_comm (p j)]

omit [Fintype n] in
/-- The derivative of a score `x_iᵀ A x_j` in the direction `H` is `h_iᵀ A x_j + x_iᵀ A h_j`. -/
private theorem hasFDerivAt_score [Finite n] (A : Matrix d d ℝ) (X : n → d → ℝ) (i j : n) :
    ∃ L : (n → d → ℝ) →L[ℝ] ℝ, HasFDerivAt (fun X : n → d → ℝ ↦ X i ⬝ᵥ A *ᵥ X j) L X ∧
      ∀ H, L H = H i ⬝ᵥ A *ᵥ X j + X i ⬝ᵥ A *ᵥ H j := by
  cases nonempty_fintype n
  let πi : (n → d → ℝ) →L[ℝ] d → ℝ := ContinuousLinearMap.proj i
  let Aj : (n → d → ℝ) →L[ℝ] d → ℝ :=
    (LinearMap.toContinuousLinearMap A.mulVecLin).comp (ContinuousLinearMap.proj j)
  let ei : d → (n → d → ℝ) →L[ℝ] ℝ := fun a ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : d ↦ ℝ) a).comp πi
  let ej : d → (n → d → ℝ) →L[ℝ] ℝ := fun a ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : d ↦ ℝ) a).comp Aj
  have hf : (fun X : n → d → ℝ ↦ X i ⬝ᵥ A *ᵥ X j) = fun X ↦ ∑ a, ei a X * ej a X := by
    funext X
    simp [ei, ej, πi, Aj, dotProduct]
  have h : HasFDerivAt (fun X ↦ ∑ a, ei a X * ej a X) (∑ a, (ei a X • ej a + ej a X • ei a)) X :=
    HasFDerivAt.fun_sum fun a _ ↦ (ei a).hasFDerivAt.fun_mul (ej a).hasFDerivAt
  refine ⟨_, hf ▸ h, fun H ↦ ?_⟩
  simp only [ei, ej, πi, Aj, FunLike.coe_sum, Finset.sum_apply, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, smul_eq_mul, Finset.sum_add_distrib,
    dotProduct]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

/-- One row of the weighted mean has a derivative, given in covariance form. -/
private theorem hasFDerivAt_attentionMean_row (A : Matrix d d ℝ) (X : n → d → ℝ) (i : n) :
    ∃ L : (n → d → ℝ) →L[ℝ] d → ℝ, HasFDerivAt (fun X ↦ attentionMean A X i) L X ∧
      ∀ H, L H = ∑ j, selfAttentionProbs A X i j • H j +
        H i ᵥ* A ᵥ* attentionCovariance A X i +
        ∑ j, (selfAttentionProbs A X i j * X i ⬝ᵥ A *ᵥ H j) • (X j - attentionMean A X i) := by
  classical
  choose S hS hSH using fun j ↦ hasFDerivAt_score A X i j
  have hP := (hasFDerivAt_softmax (fun j ↦ X i ⬝ᵥ A *ᵥ X j)).comp X (hasFDerivAt_pi.2 hS)
  have hf : (fun X ↦ attentionMean A X i) =
      fun X ↦ ∑ j, softmax (fun l ↦ X i ⬝ᵥ A *ᵥ X l) j • X j := by
    funext X
    simp only [attentionMean_def, selfAttentionProbs_def]
  have h := HasFDerivAt.fun_sum (u := Finset.univ)
    (A := fun j (X : n → d → ℝ) ↦ softmax (fun l ↦ X i ⬝ᵥ A *ᵥ X l) j • X j) fun j _ ↦
      ((hasFDerivAt_apply (𝕜 := ℝ) j _).comp X hP).fun_smul (hasFDerivAt_apply (𝕜 := ℝ) j X)
  refine ⟨_, hf ▸ h, fun H ↦ ?_⟩
  have hsum := sum_softmaxJacobian_mulVec_smul (softmax fun j ↦ X i ⬝ᵥ A *ᵥ X j)
    (fun j ↦ H i ⬝ᵥ A *ᵥ X j + X i ⬝ᵥ A *ᵥ H j) X
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Function.comp_apply, LinearMap.coe_toContinuousLinearMap',
    toLin'_apply', mulVecLin_apply, ContinuousLinearMap.coe_pi', hSH, Finset.sum_add_distrib]
    at hsum ⊢
  rw [hsum, vecMul_attentionCovariance, ← selfAttentionProbs_def, ← attentionMean_def]
  simp only [mul_add, add_smul, Finset.sum_add_distrib, dotProduct_mulVec, add_assoc]

/-- The weighted mean of the tokens is differentiable. -/
theorem differentiable_attentionMean (A : Matrix d d ℝ) :
    Differentiable ℝ (attentionMean (n := n) A) := fun X ↦
  differentiableAt_pi.2 fun i ↦ (hasFDerivAt_attentionMean_row A X i).choose_spec.1.differentiableAt

/-- **The derivative of the weighted mean in covariance form.** In the direction `H` (rows
`h_j`), row `i` of the derivative of `attentionMean A` is
the row vector `Σ_j P_ij h_jᵀ + h_iᵀ A Cov_i + Σ_j P_ij (x_iᵀ A h_j) (x_j - μ_i)ᵀ`. -/
theorem fderiv_attentionMean_apply (A : Matrix d d ℝ) (X H : n → d → ℝ) (i : n) :
    fderiv ℝ (attentionMean A) X H i = ∑ j, selfAttentionProbs A X i j • H j +
      H i ᵥ* A ᵥ* attentionCovariance A X i +
      ∑ j, (selfAttentionProbs A X i j * X i ⬝ᵥ A *ᵥ H j) • (X j - attentionMean A X i) := by
  rw [fderiv_pi fun i ↦ (hasFDerivAt_attentionMean_row A X i).choose_spec.1.differentiableAt,
    ContinuousLinearMap.pi_apply, (hasFDerivAt_attentionMean_row A X i).choose_spec.1.fderiv,
    (hasFDerivAt_attentionMean_row A X i).choose_spec.2]

/-- Multiplying every row by `B` on the right, as a continuous linear map. -/
private def vecMulRows (B : Matrix d e ℝ) : (n → d → ℝ) →L[ℝ] n → e → ℝ :=
  ContinuousLinearMap.pi fun i ↦
    (LinearMap.toContinuousLinearMap B.vecMulLinear).comp (ContinuousLinearMap.proj i)

/-- Self-attention is the weighted mean followed by `vecMulRows B`, so its derivative is that of
the weighted mean followed by `vecMulRows B`. -/
private theorem hasFDerivAt_selfAttention (A : Matrix d d ℝ) (B : Matrix d e ℝ)
    (X : n → d → ℝ) :
    HasFDerivAt (selfAttention A B) ((vecMulRows B).comp (fderiv ℝ (attentionMean A) X)) X := by
  have h : selfAttention A B = vecMulRows (n := n) B ∘ attentionMean A := by
    funext X i
    simp [vecMulRows, selfAttention_def]
  rw [h]
  exact (vecMulRows B).hasFDerivAt.comp X (differentiable_attentionMean A X).hasFDerivAt

/-- Self-attention is differentiable. -/
theorem differentiable_selfAttention (A : Matrix d d ℝ) (B : Matrix d e ℝ) :
    Differentiable ℝ (selfAttention (n := n) A B) := fun X ↦
  (hasFDerivAt_selfAttention A B X).differentiableAt

/-- **The derivative of self-attention in covariance form.** In the direction `H` (rows `h_j`),
row `i` of the derivative of self-attention is
the row vector `(Σ_j P_ij h_jᵀ + h_iᵀ A Cov_i + Σ_j P_ij (x_iᵀ A h_j) (x_j - μ_i)ᵀ) B`. -/
theorem fderiv_selfAttention_apply (A : Matrix d d ℝ) (B : Matrix d e ℝ) (X H : n → d → ℝ)
    (i : n) :
    fderiv ℝ (selfAttention A B) X H i = (∑ j, selfAttentionProbs A X i j • H j +
      H i ᵥ* A ᵥ* attentionCovariance A X i +
      ∑ j, (selfAttentionProbs A X i j * X i ⬝ᵥ A *ᵥ H j) • (X j - attentionMean A X i)) ᵥ* B := by
  rw [(hasFDerivAt_selfAttention A B X).fderiv, ← fderiv_attentionMean_apply]
  simp [vecMulRows]

end Deriv

end TauCeti
