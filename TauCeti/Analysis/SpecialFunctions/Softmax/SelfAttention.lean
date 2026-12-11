/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.Analysis.SpecialFunctions.Softmax.Attention

/-!
# Self-attention and the covariance form of its derivative

Dot-product self-attention sends a sequence of tokens, the rows `x_j` of `X : n → d → ℝ`, to the
rows `Σ_j P_ij x_jᵀ B`, where `B : Matrix d e ℝ` is a value matrix and the weights
`P_i· = softmax (j ↦ x_iᵀ A x_j)` are the softmax of the scores of a bilinear form
`A : Matrix d d ℝ`. Scaled dot-product attention with queries `X W_Q`, keys `X W_K` and values
`X B` is self-attention with the form `A = W_Q W_Kᵀ / √k`. Conversely, self-attention is scaled
dot-product attention with queries `X (√(card d) A)`, keys `X` and values `X B`, and its derivative
is obtained from that of attention (`TauCeti.hasFDerivAt_attention`).

The derivative of self-attention has a covariance form: in row `i` and direction `H` (rows `h_j`)
it is the row vector `(Σ_j P_ij h_jᵀ + h_iᵀ A Cov_i + Σ_j P_ij (x_iᵀ A h_j) (x_j - μ_i)ᵀ) B`,
where `μ_i = Σ_j P_ij x_j` is the mean of the tokens under the weights of row `i` and
`Cov_i = Σ_j P_ij x_j x_jᵀ - μ_i μ_iᵀ` is their covariance matrix. The covariance term can grow
quadratically with the size of the tokens: for `N` tokens with rows `x_0 = 0`, `x_1 = r u` and
`x_j = 0` otherwise, the weights of row `0` are uniform and
`Cov_0 = r² (N - 1) / N² u uᵀ`. This is the mechanism behind the failure of the Lipschitz property
of dot-product self-attention when there are at least two tokens and `A` and `B` are nonzero.

## Main definitions

* `TauCeti.selfAttentionProbs`: the weights `P_i· = softmax (j ↦ x_iᵀ A x_j)`.
* `TauCeti.attentionMean`: the weighted mean `μ_i = Σ_j P_ij x_j` of the tokens.
* `TauCeti.selfAttention`: self-attention, row `i` being `μ_iᵀ B = Σ_j P_ij x_jᵀ B`.
* `TauCeti.attentionCovariance`: the covariance `Σ_j P_ij x_j x_jᵀ - μ_i μ_iᵀ` under the
  self-attention weights of row `i`, the weighted covariance `TauCeti.weightedCovariance` of the
  tokens for the weights `P_i·`.

## Main results

* `TauCeti.attention_vecMul_eq_selfAttention`: attention with query, key and value weights is
  self-attention.
* `TauCeti.selfAttention_eq_attention`, `TauCeti.attentionMean_eq_attention`: self-attention and
  the weighted mean are scaled dot-product attention.
* `TauCeti.vecMul_attentionCovariance`: `uᵀ Cov_i = Σ_j P_ij (uᵀ x_j) (x_j - μ_i)ᵀ`.
* `TauCeti.selfAttentionProbs_of_eq_zero`: the weights of a zero query row are uniform.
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
  weightedCovariance (selfAttentionProbs A X i) X

/-! ### Basic API -/

omit [Fintype n] in
/-- Scaled dot-product attention scores with queries `y_iᵀ (√(card d) A)` and keys `z_j` are the
scores `y_iᵀ A z_j` of the bilinear form `A`. When `d` is empty both sides are `0`. -/
theorem attentionScores_vecMul_sqrt_smul (A : Matrix d d ℝ) (Y Z : n → d → ℝ) (i j : n) :
    attentionScores (fun i ↦ Y i ᵥ* (√(Fintype.card d : ℝ) • A)) Z i j = Y i ⬝ᵥ A *ᵥ Z j := by
  rcases isEmpty_or_nonempty d with hd | hd
  · simp [attentionScores_apply, dotProduct]
  rw [attentionScores_apply, vecMul_smul, smul_dotProduct, smul_eq_mul, ← dotProduct_mulVec,
    mul_div_cancel_left₀ _ (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne']


section Basic

variable (A : Matrix d d ℝ) (X : n → d → ℝ) (i : n)

/-- The self-attention weights are the softmax of the scores `x_iᵀ A x_j`. -/
theorem selfAttentionProbs_def :
    selfAttentionProbs A X i = softmax fun j ↦ X i ⬝ᵥ A *ᵥ X j := by
  rw [selfAttentionProbs.eq_def]

/-- The self-attention weights are the weights of scaled dot-product attention with queries
`x_iᵀ (√(card d) A)` and keys `x_j`. -/
theorem selfAttentionProbs_eq_attentionProbs :
    selfAttentionProbs A X i =
      attentionProbs (fun i ↦ X i ᵥ* (√(Fintype.card d : ℝ) • A)) X i := by
  rw [selfAttentionProbs_def, attentionProbs_def]
  exact congrArg softmax (funext fun j ↦ (attentionScores_vecMul_sqrt_smul A X X i j).symm)

/-- Every self-attention weight is positive. -/
theorem selfAttentionProbs_pos (j : n) : 0 < selfAttentionProbs A X i j := by
  rw [selfAttentionProbs_eq_attentionProbs]
  exact attentionProbs_pos _ _ _ j

/-- When the query row `x_i` is zero, every score of row `i` is zero and the self-attention weights
of row `i` are uniform. -/
theorem selfAttentionProbs_of_eq_zero (h : X i = 0) :
    selfAttentionProbs A X i = fun _ ↦ (Fintype.card n : ℝ)⁻¹ := by
  simp [selfAttentionProbs_def, h]

/-- The self-attention weights of each row sum to one. -/
@[simp]
theorem sum_selfAttentionProbs : ∑ j, selfAttentionProbs A X i j = 1 := by
  have : Nonempty n := ⟨i⟩
  rw [selfAttentionProbs_eq_attentionProbs, sum_attentionProbs]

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

/-- The covariance matrix of row `i` is the weighted covariance of the tokens under the
self-attention weights of row `i`. -/
theorem attentionCovariance_def :
    attentionCovariance A X i = weightedCovariance (selfAttentionProbs A X i) X := by
  rw [attentionCovariance.eq_def]

/-- The covariance matrix of the tokens is `Σ_j P_ij x_j x_jᵀ - μ_i μ_iᵀ`. -/
theorem attentionCovariance_eq_sum_sub_vecMulVec :
    attentionCovariance A X i = ∑ j, selfAttentionProbs A X i j • vecMulVec (X j) (X j) -
      vecMulVec (attentionMean A X i) (attentionMean A X i) := by
  rw [attentionCovariance_def, weightedCovariance_def, attentionMean_def]

/-- The entries of the covariance matrix: `Cov_i a b = Σ_j P_ij x_ja x_jb - μ_ia μ_ib`. -/
@[simp]
theorem attentionCovariance_apply (a b : d) :
    attentionCovariance A X i a b = ∑ j, selfAttentionProbs A X i j * X j a * X j b -
      attentionMean A X i a * attentionMean A X i b := by
  rw [attentionCovariance_def, weightedCovariance_apply, attentionMean_def]

/-- The covariance matrix applied to a row vector `u`:
`uᵀ Cov_i = Σ_j P_ij (uᵀ x_j) (x_j - μ_i)ᵀ`. -/
theorem vecMul_attentionCovariance (u : d → ℝ) :
    u ᵥ* attentionCovariance A X i =
      ∑ j, (selfAttentionProbs A X i j * (u ⬝ᵥ X j)) • (X j - attentionMean A X i) := by
  rw [attentionCovariance_def, vecMul_weightedCovariance, attentionMean_def]

end Basic

/-! ### Self-attention as scaled dot-product attention -/

section Attention

/-- Self-attention is scaled dot-product attention with queries `x_iᵀ (√(card d) A)`, keys `x_j`
and values `x_jᵀ B`. -/
theorem selfAttention_eq_attention (A : Matrix d d ℝ) (B : Matrix d e ℝ) (X : n → d → ℝ) :
    selfAttention A B X =
      attention (fun i ↦ X i ᵥ* (√(Fintype.card d : ℝ) • A)) X fun j ↦ X j ᵥ* B := by
  funext i
  rw [selfAttention_apply, attention_def, selfAttentionProbs_eq_attentionProbs]

/-- The weighted mean of the tokens is scaled dot-product attention with queries
`x_iᵀ (√(card d) A)`, and with the tokens `x_j` as keys and values. -/
theorem attentionMean_eq_attention (A : Matrix d d ℝ) (X : n → d → ℝ) :
    attentionMean A X = attention (fun i ↦ X i ᵥ* (√(Fintype.card d : ℝ) • A)) X X := by
  funext i
  rw [attentionMean_def, attention_def, selfAttentionProbs_eq_attentionProbs]

variable {k : Type*} [Fintype k]

omit [Fintype n] in
/-- Scaled dot-product attention scores with queries `y_iᵀ W_Q` and keys `z_jᵀ W_K` are the scores
`y_iᵀ A z_j` of the bilinear form `A = (√(card k))⁻¹ W_Q W_Kᵀ`. -/
theorem attentionScores_vecMul (WQ WK : Matrix d k ℝ) (Y Z : n → d → ℝ) (i j : n) :
    attentionScores (fun i ↦ Y i ᵥ* WQ) (fun j ↦ Z j ᵥ* WK) i j =
      Y i ⬝ᵥ ((√(Fintype.card k : ℝ))⁻¹ • (WQ * WKᵀ)) *ᵥ Z j := by
  rw [attentionScores_apply, smul_mulVec, dotProduct_smul, ← mulVec_mulVec, mulVec_transpose,
    dotProduct_mulVec, smul_eq_mul, div_eq_inv_mul]

/-- **Self-attention with query, key and value weights.** Scaled dot-product attention with
queries `X W_Q`, keys `X W_K` and values `X B` is self-attention with the bilinear form
`(√(card k))⁻¹ W_Q W_Kᵀ` and value matrix `B`. -/
theorem attention_vecMul_eq_selfAttention (WQ WK : Matrix d k ℝ) (B : Matrix d e ℝ)
    (X : n → d → ℝ) :
    attention (fun i ↦ X i ᵥ* WQ) (fun j ↦ X j ᵥ* WK) (fun j ↦ X j ᵥ* B) =
      selfAttention ((√(Fintype.card k : ℝ))⁻¹ • (WQ * WKᵀ)) B X := by
  have hP (i : n) : attentionProbs (fun i ↦ X i ᵥ* WQ) (fun j ↦ X j ᵥ* WK) i =
      selfAttentionProbs ((√(Fintype.card k : ℝ))⁻¹ • (WQ * WKᵀ)) X i := by
    rw [attentionProbs_def, selfAttentionProbs_def]
    exact congrArg softmax (funext fun j ↦ attentionScores_vecMul WQ WK X X i j)
  funext i
  rw [attention_def, selfAttention_apply, hP]

end Attention

/-! ### The derivative -/

section Deriv

/-- The weighted mean of the tokens has a derivative: it is scaled dot-product attention composed
with the continuous linear map `X ↦ (X (√(card d) A), X, X)` (`TauCeti.attentionMean_eq_attention`),
so its derivative is that of attention in the direction `(H (√(card d) A), H, H)`. -/
private theorem hasFDerivAt_attentionMean (A : Matrix d d ℝ) (X : n → d → ℝ) :
    ∃ L : (n → d → ℝ) →L[ℝ] n → d → ℝ, HasFDerivAt (attentionMean A) L X ∧
      ∀ H, L H = attentionDeriv (fun i ↦ X i ᵥ* (√(Fintype.card d : ℝ) • A)) X X
        (fun i ↦ H i ᵥ* (√(Fintype.card d : ℝ) • A)) H H := by
  let φ : (n → d → ℝ) →L[ℝ] (n → d → ℝ) × (n → d → ℝ) × (n → d → ℝ) :=
    (ContinuousLinearMap.piMap fun _ : n ↦
      LinearMap.toContinuousLinearMap (√(Fintype.card d : ℝ) • A).vecMulLinear).prod
      ((ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.id ℝ _))
  have hφ (Y : n → d → ℝ) :
      φ Y = (fun i ↦ Y i ᵥ* (√(Fintype.card d : ℝ) • A), Y, Y) := rfl
  have hf : attentionMean A = (fun x : (n → d → ℝ) × (n → d → ℝ) × (n → d → ℝ) ↦
      attention x.1 x.2.1 x.2.2) ∘ φ := by
    funext Y
    rw [Function.comp_apply, hφ, attentionMean_eq_attention]
  refine ⟨_, hf ▸ (hasFDerivAt_attention (φ X).1 (φ X).2.1 (φ X).2.2).comp X φ.hasFDerivAt,
    fun H ↦ ?_⟩
  rw [ContinuousLinearMap.comp_apply, hφ, hφ, attentionDerivCLM_apply]

/-- **The derivative of the weighted mean in covariance form.** In the direction `H` (rows
`h_j`), row `i` of the derivative of `attentionMean A` is
the row vector `Σ_j P_ij h_jᵀ + h_iᵀ A Cov_i + Σ_j P_ij (x_iᵀ A h_j) (x_j - μ_i)ᵀ`. -/
theorem fderiv_attentionMean_apply (A : Matrix d d ℝ) (X H : n → d → ℝ) (i : n) :
    fderiv ℝ (attentionMean A) X H i = ∑ j, selfAttentionProbs A X i j • H j +
      H i ᵥ* A ᵥ* attentionCovariance A X i +
      ∑ j, (selfAttentionProbs A X i j * X i ⬝ᵥ A *ᵥ H j) • (X j - attentionMean A X i) := by
  obtain ⟨L, hL, hLH⟩ := hasFDerivAt_attentionMean A X
  rw [hL.fderiv, hLH, attentionDeriv_def, ← selfAttentionProbs_eq_attentionProbs]
  simp only [attentionScores_vecMul_sqrt_smul]
  -- The centring identity for the softmax Jacobian applied to the derivative
  -- `h_iᵀ A x_j + x_iᵀ A h_j` of the scores.
  have hJ (w : n → ℝ) :
      ∑ j, (selfAttentionProbs A X i j * (w j - ∑ l, selfAttentionProbs A X i l * w l)) • X j =
        ∑ j, (selfAttentionProbs A X i j * w j) • (X j - attentionMean A X i) := by
    classical
    rw [attentionMean_def, ← sum_softmaxJacobian_mulVec_smul]
    simp only [softmaxJacobian_mulVec, dotProduct]
  rw [hJ, vecMul_attentionCovariance]
  simp only [mul_add, add_smul, Finset.sum_add_distrib, dotProduct_mulVec, add_assoc]

/-- The weighted mean of the tokens is differentiable. -/
theorem differentiable_attentionMean (A : Matrix d d ℝ) :
    Differentiable ℝ (attentionMean (n := n) A) := fun X ↦
  (hasFDerivAt_attentionMean A X).choose_spec.1.differentiableAt

/-- Self-attention is the weighted mean followed by right multiplication by `B`, so its
derivative is that of the weighted mean followed by right multiplication by `B`. -/
private theorem hasFDerivAt_selfAttention (A : Matrix d d ℝ) (B : Matrix d e ℝ)
    (X : n → d → ℝ) :
    HasFDerivAt (selfAttention A B)
      ((ContinuousLinearMap.piMap fun _ : n ↦ LinearMap.toContinuousLinearMap B.vecMulLinear).comp
        (fderiv ℝ (attentionMean A) X)) X := by
  have h : selfAttention A B = (ContinuousLinearMap.piMap fun _ : n ↦
      LinearMap.toContinuousLinearMap B.vecMulLinear) ∘ attentionMean (n := n) A := by
    funext X i
    simp [selfAttention_def]
  rw [h]
  exact (ContinuousLinearMap.piMap fun _ : n ↦
    LinearMap.toContinuousLinearMap B.vecMulLinear).hasFDerivAt.comp X
    (differentiable_attentionMean A X).hasFDerivAt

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
  simp

end Deriv

end TauCeti
