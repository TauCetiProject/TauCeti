/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
public import TauCeti.Analysis.SpecialFunctions.Softmax.Attention
import TauCeti.Algebra.BigOperators.Module
import TauCeti.Analysis.Matrix.VecMulRows
import TauCeti.Data.Matrix.Mul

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
`Cov_i = Σ_j P_ij (x_j - μ_i) (x_j - μ_i)ᵀ = Σ_j P_ij x_j x_jᵀ - μ_i μ_iᵀ` is their covariance
matrix. The covariance term can grow quadratically with the size of the tokens: for `N ≥ 2`
tokens with rows `x_0 = 0`, `x_1 = r u` and `x_j = 0` otherwise, the weights of row `0` are
uniform and `Cov_0 = r² (N - 1) / N² u uᵀ`. This growth is why dot-product self-attention on at
least two tokens, with nonzero `A` and `B`, is not globally Lipschitz (Kim–Papamakarios–Mnih,
Theorem 3.1).

## Main definitions

* `TauCeti.selfAttentionProbs`: the weights `P_i· = softmax (j ↦ x_iᵀ A x_j)`.
* `TauCeti.attentionMean`: the weighted mean `μ_i = Σ_j P_ij x_j` of the tokens.
* `TauCeti.selfAttention`: self-attention, row `i` being `μ_iᵀ B = Σ_j P_ij x_jᵀ B`.
* `TauCeti.attentionCovariance`: the covariance `Σ_j P_ij (x_j - μ_i) (x_j - μ_i)ᵀ` of the tokens
  under the self-attention weights of row `i`.

## Main results

* `TauCeti.attention_vecMul_eq_selfAttention`: attention with query, key and value weights is
  self-attention; `TauCeti.attentionProbs_vecMul_eq_selfAttentionProbs`: so are its weights.
* `TauCeti.selfAttention_eq_attention`, `TauCeti.attentionMean_eq_attention`: self-attention and
  the weighted mean are scaled dot-product attention.
* `TauCeti.attentionCovariance_eq_sum_smul_vecMulVec_sub_vecMulVec`: the covariance is
  `Σ_j P_ij x_j x_jᵀ - μ_i μ_iᵀ`; `TauCeti.posSemidef_attentionCovariance`: it is positive
  semidefinite.
* `TauCeti.vecMul_attentionCovariance`: `uᵀ Cov_i = Σ_j P_ij (uᵀ x_j) (x_j - μ_i)ᵀ`.
* `TauCeti.selfAttentionProbs_of_eq_zero`: the weights of a zero query row are uniform.
* `TauCeti.fderiv_attentionMean_apply`, `TauCeti.fderiv_selfAttention_apply`: the derivative of
  the weighted mean and of self-attention, in covariance form.
* `TauCeti.not_lipschitzWith_selfAttention`: with at least two tokens, `A ≠ 0` and `B ≠ 0`,
  self-attention is not `K`-Lipschitz for the sup norm, whatever `K`.
* `TauCeti.exists_lipschitzWith_selfAttention_iff`,
  `TauCeti.exists_lipschitzWith_attention_vecMul_iff`: for any norms on the input and output,
  self-attention is Lipschitz exactly when there is at most one token, the score form vanishes
  or the value matrix vanishes. In all three cases it is linear.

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

/-- The covariance matrix `Σ_j P_ij (x_j - μ_i) (x_j - μ_i)ᵀ` of the rows of `X` under the
self-attention weights of row `i`. -/
def attentionCovariance (A : Matrix d d ℝ) (X : n → d → ℝ) (i : n) : Matrix d d ℝ :=
  ∑ j, selfAttentionProbs A X i j •
    vecMulVec (X j - attentionMean A X i) (X j - attentionMean A X i)

/-! ### Basic API -/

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
@[simp]
theorem selfAttentionProbs_of_eq_zero (h : X i = 0) :
    selfAttentionProbs A X i = fun _ ↦ (Fintype.card n : ℝ)⁻¹ := by
  simp [selfAttentionProbs_def, h]

/-- With the zero bilinear form every score is zero and the self-attention weights are
uniform. -/
@[simp]
theorem selfAttentionProbs_zero :
    selfAttentionProbs (0 : Matrix d d ℝ) X i = fun _ ↦ (Fintype.card n : ℝ)⁻¹ := by
  simp [selfAttentionProbs_def]

/-- The self-attention weights of each row sum to one. -/
@[simp]
theorem sum_selfAttentionProbs : ∑ j, selfAttentionProbs A X i j = 1 := by
  have : Nonempty n := ⟨i⟩
  rw [selfAttentionProbs_eq_attentionProbs, sum_attentionProbs]

/-- The weighted mean of the tokens is `Σ_j P_ij x_j`. -/
theorem attentionMean_def : attentionMean A X i = ∑ j, selfAttentionProbs A X i j • X j := by
  rw [attentionMean.eq_def]

/-- With a single token the attention mean is the token itself, regardless of the scores. -/
@[simp]
theorem attentionMean_of_subsingleton [Subsingleton n] : attentionMean A X i = X i := by
  have h := sum_selfAttentionProbs A X i
  rw [Fintype.sum_subsingleton _ i] at h
  rw [attentionMean_def, Fintype.sum_subsingleton _ i, h, one_smul]

/-- With zero score form every attention mean is the arithmetic mean of the tokens. -/
theorem attentionMean_zero :
    attentionMean 0 X i = (Fintype.card n : ℝ)⁻¹ • ∑ j, X j := by
  rw [attentionMean_def, selfAttentionProbs_zero, Finset.smul_sum]

/-- The entries of the weighted mean: `μ_ic = Σ_j P_ij x_jc`. -/
theorem attentionMean_apply (c : d) :
    attentionMean A X i c = ∑ j, selfAttentionProbs A X i j * X j c := by
  simp [attentionMean_def, Finset.sum_apply]

/-- Row `i` of self-attention is `μ_iᵀ B`. -/
theorem selfAttention_def (B : Matrix d e ℝ) :
    selfAttention A B X i = attentionMean A X i ᵥ* B := by
  rw [selfAttention.eq_def]

/-- Row `i` of self-attention is `Σ_j P_ij x_jᵀ B`. -/
theorem selfAttention_eq_sum_smul_vecMul (B : Matrix d e ℝ) :
    selfAttention A B X i = ∑ j, selfAttentionProbs A X i j • (X j ᵥ* B) := by
  simp only [selfAttention_def, attentionMean_def, sum_vecMul, smul_vecMul]

/-- The entries of self-attention: `selfAttention A B X i c = Σ_j P_ij (x_jᵀ B)_c`. -/
theorem selfAttention_apply (B : Matrix d e ℝ) (c : e) :
    selfAttention A B X i c = ∑ j, selfAttentionProbs A X i j * (X j ᵥ* B) c := by
  simp [selfAttention_eq_sum_smul_vecMul, Finset.sum_apply]

/-- With the identity as value matrix, self-attention is the weighted mean of the tokens. -/
@[simp]
theorem selfAttention_one [DecidableEq d] :
    selfAttention A (1 : Matrix d d ℝ) X = attentionMean A X := by
  funext i
  rw [selfAttention_def, vecMul_one]

/-- With the zero value matrix, self-attention is zero. -/
@[simp]
theorem selfAttention_zero : selfAttention A (0 : Matrix d e ℝ) X = 0 := by
  funext i
  rw [selfAttention_def, vecMul_zero, Pi.zero_apply]

end Basic

/-! ### The covariance matrix -/

section Covariance

variable (A : Matrix d d ℝ) (X : n → d → ℝ) (i : n)

/-- The covariance matrix of row `i` is `Σ_j P_ij (x_j - μ_i) (x_j - μ_i)ᵀ`. -/
theorem attentionCovariance_def :
    attentionCovariance A X i = ∑ j, selfAttentionProbs A X i j •
      vecMulVec (X j - attentionMean A X i) (X j - attentionMean A X i) := by
  rw [attentionCovariance.eq_def]

/-- The covariance matrix applied to a row vector `u`:
`uᵀ Cov_i = Σ_j P_ij (uᵀ x_j) (x_j - μ_i)ᵀ`. -/
theorem vecMul_attentionCovariance (u : d → ℝ) :
    u ᵥ* attentionCovariance A X i =
      ∑ j, (selfAttentionProbs A X i j * (u ⬝ᵥ X j)) • (X j - attentionMean A X i) := by
  simp only [attentionCovariance_def, vecMul_sum, vecMul_smul, vecMul_vecMulVec, smul_smul]
  -- Replacing the centre `μ_i` of `uᵀ (x_j - μ_i)` by `0` changes nothing, since the weights
  -- sum to one.
  simpa [attentionMean_def] using (sum_mul_map_sub_smul_sub_sum_smul
    (sum_selfAttentionProbs A X i) X (dotProductBilin ℝ ℝ u) 0).symm

/-- The entries of the covariance matrix: `Cov_i a b = Σ_j P_ij x_ja x_jb - μ_ia μ_ib`. -/
@[simp]
theorem attentionCovariance_apply (a b : d) :
    attentionCovariance A X i a b = ∑ j, selfAttentionProbs A X i j * X j a * X j b -
      attentionMean A X i a * attentionMean A X i b := by
  classical
  -- Row `a` of the covariance matrix is `(e_a)ᵀ Cov_i = Σ_j P_ij x_ja (x_j - μ_i)ᵀ`.
  have h := congrFun (vecMul_attentionCovariance A X i (Pi.single a 1)) b
  rw [single_one_vecMul, row_apply] at h
  simp only [h, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, single_one_dotProduct, attentionMean_apply]

/-- The covariance matrix of the tokens is `Σ_j P_ij x_j x_jᵀ - μ_i μ_iᵀ`. -/
theorem attentionCovariance_eq_sum_smul_vecMulVec_sub_vecMulVec :
    attentionCovariance A X i = ∑ j, selfAttentionProbs A X i j • vecMulVec (X j) (X j) -
      vecMulVec (attentionMean A X i) (attentionMean A X i) := by
  ext a b
  simp [Matrix.sum_apply, vecMulVec_apply, mul_assoc]

/-- The covariance matrix of the tokens is positive semidefinite: it is a nonnegative combination
of the outer products `(x_j - μ_i) (x_j - μ_i)ᵀ`. -/
theorem posSemidef_attentionCovariance : (attentionCovariance A X i).PosSemidef := by
  rw [attentionCovariance_def]
  refine posSemidef_sum _ fun j _ ↦ PosSemidef.smul ?_ (selfAttentionProbs_pos A X i j).le
  simpa using posSemidef_vecMulVec_self_star (X j - attentionMean A X i)

end Covariance

/-! ### Self-attention as scaled dot-product attention -/

section Attention

/-- Self-attention is scaled dot-product attention with queries `x_iᵀ (√(card d) A)`, keys `x_j`
and values `x_jᵀ B`. -/
theorem selfAttention_eq_attention (A : Matrix d d ℝ) (B : Matrix d e ℝ) (X : n → d → ℝ) :
    selfAttention A B X =
      attention (fun i ↦ X i ᵥ* (√(Fintype.card d : ℝ) • A)) X fun j ↦ X j ᵥ* B := by
  funext i
  rw [selfAttention_eq_sum_smul_vecMul, attention_def, selfAttentionProbs_eq_attentionProbs]

/-- The weighted mean of the tokens is scaled dot-product attention with queries
`x_iᵀ (√(card d) A)`, and with the tokens `x_j` as keys and values. -/
theorem attentionMean_eq_attention (A : Matrix d d ℝ) (X : n → d → ℝ) :
    attentionMean A X = attention (fun i ↦ X i ᵥ* (√(Fintype.card d : ℝ) • A)) X X := by
  funext i
  rw [attentionMean_def, attention_def, selfAttentionProbs_eq_attentionProbs]

variable {k : Type*} [Fintype k]

/-- The weights of scaled dot-product attention with queries `X W_Q` and keys `X W_K` are the
self-attention weights of the bilinear form `(√(card k))⁻¹ W_Q W_Kᵀ`. -/
theorem attentionProbs_vecMul_eq_selfAttentionProbs (WQ WK : Matrix d k ℝ) (X : n → d → ℝ)
    (i : n) :
    attentionProbs (fun i ↦ X i ᵥ* WQ) (fun j ↦ X j ᵥ* WK) i =
      selfAttentionProbs ((√(Fintype.card k : ℝ))⁻¹ • (WQ * WKᵀ)) X i := by
  rw [attentionProbs_def, selfAttentionProbs_def]
  exact congrArg softmax (funext fun j ↦ attentionScores_vecMul WQ WK X X i j)

/-- **Self-attention with query, key and value weights.** Scaled dot-product attention with
queries `X W_Q`, keys `X W_K` and values `X B` is self-attention with the bilinear form
`(√(card k))⁻¹ W_Q W_Kᵀ` and value matrix `B`. -/
theorem attention_vecMul_eq_selfAttention (WQ WK : Matrix d k ℝ) (B : Matrix d e ℝ)
    (X : n → d → ℝ) :
    attention (fun i ↦ X i ᵥ* WQ) (fun j ↦ X j ᵥ* WK) (fun j ↦ X j ᵥ* B) =
      selfAttention ((√(Fintype.card k : ℝ))⁻¹ • (WQ * WKᵀ)) B X := by
  funext i
  rw [attention_def, selfAttention_eq_sum_smul_vecMul, attentionProbs_vecMul_eq_selfAttentionProbs]

end Attention

/-! ### The derivative -/

section Deriv

omit [Fintype n] in
/-- The inputs `X ↦ (X (√(card d) A), X, X)` of the attention computing the weighted mean, as a
continuous linear map. -/
private def attentionMeanInputs (A : Matrix d d ℝ) :
    (n → d → ℝ) →L[ℝ] (n → d → ℝ) × (n → d → ℝ) × (n → d → ℝ) :=
  (vecMulRowsCLM (√(Fintype.card d : ℝ) • A)).prod
    ((ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.id ℝ _))

omit [Fintype n] in
/-- `TauCeti.attentionMeanInputs A` sends `Y` to `(Y (√(card d) A), Y, Y)`. -/
private theorem attentionMeanInputs_apply (A : Matrix d d ℝ) (Y : n → d → ℝ) :
    attentionMeanInputs A Y = (fun i ↦ Y i ᵥ* (√(Fintype.card d : ℝ) • A), Y, Y) := by
  rw [attentionMeanInputs, ContinuousLinearMap.prod_apply, ContinuousLinearMap.prod_apply,
    vecMulRowsCLM_apply, ContinuousLinearMap.id_apply]

/-- The weighted mean of the tokens is attention composed with `TauCeti.attentionMeanInputs`
(`TauCeti.attentionMean_eq_attention`), so its derivative is that of attention composed with this
linear map. -/
private theorem hasFDerivAt_attentionMean (A : Matrix d d ℝ) (X : n → d → ℝ) :
    HasFDerivAt (attentionMean A)
      ((attentionDerivCLM (fun i ↦ X i ᵥ* (√(Fintype.card d : ℝ) • A)) X X).comp
        (attentionMeanInputs A)) X := by
  have hf : attentionMean A = (fun x : (n → d → ℝ) × (n → d → ℝ) × (n → d → ℝ) ↦
      attention x.1 x.2.1 x.2.2) ∘ attentionMeanInputs A := by
    funext Y
    rw [Function.comp_apply, attentionMeanInputs_apply, attentionMean_eq_attention]
  have h := hasFDerivAt_attention (fun i ↦ X i ᵥ* (√(Fintype.card d : ℝ) • A)) X X
  rw [← attentionMeanInputs_apply] at h
  rw [hf]
  exact h.comp X (attentionMeanInputs A).hasFDerivAt

/-- The weighted mean of the tokens is differentiable. -/
theorem differentiable_attentionMean (A : Matrix d d ℝ) :
    Differentiable ℝ (attentionMean (n := n) A) := fun X ↦
  (hasFDerivAt_attentionMean A X).differentiableAt

/-- **The derivative of the weighted mean in covariance form.** In the direction `H` (rows
`h_j`), row `i` of the derivative of `attentionMean A` is
the row vector `Σ_j P_ij h_jᵀ + h_iᵀ A Cov_i + Σ_j P_ij (x_iᵀ A h_j) (x_j - μ_i)ᵀ`. -/
theorem fderiv_attentionMean_apply (A : Matrix d d ℝ) (X H : n → d → ℝ) (i : n) :
    fderiv ℝ (attentionMean A) X H i = ∑ j, selfAttentionProbs A X i j • H j +
      H i ᵥ* A ᵥ* attentionCovariance A X i +
      ∑ j, (selfAttentionProbs A X i j * X i ⬝ᵥ A *ᵥ H j) • (X j - attentionMean A X i) := by
  rw [(hasFDerivAt_attentionMean A X).fderiv, ContinuousLinearMap.comp_apply,
    attentionMeanInputs_apply, attentionDerivCLM_apply, attentionDeriv_eq_sum_smul_sub_attention,
    ← attentionMean_eq_attention, ← selfAttentionProbs_eq_attentionProbs]
  simp only [attentionScores_vecMul_sqrt_smul, mul_add, add_smul, Finset.sum_add_distrib,
    dotProduct_mulVec, ← vecMul_attentionCovariance, add_assoc]

/-- Self-attention is the weighted mean followed by right multiplication of every row by `B`. -/
private theorem hasFDerivAt_selfAttention (A : Matrix d d ℝ) (B : Matrix d e ℝ)
    (X : n → d → ℝ) :
    HasFDerivAt (selfAttention A B)
      ((vecMulRowsCLM B).comp (fderiv ℝ (attentionMean A) X)) X := by
  have h : selfAttention A B = vecMulRowsCLM B ∘ attentionMean (n := n) A := by
    funext X i
    rw [Function.comp_apply, vecMulRowsCLM_apply, selfAttention_def]
  rw [h]
  exact (vecMulRowsCLM B).hasFDerivAt.comp X (differentiable_attentionMean A X).hasFDerivAt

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
  rw [(hasFDerivAt_selfAttention A B X).fderiv, ContinuousLinearMap.comp_apply,
    vecMulRowsCLM_apply, ← fderiv_attentionMean_apply]

end Deriv

/-! ### Self-attention is not Lipschitz -/

/-- **Dot-product self-attention is not Lipschitz.** With at least two tokens, if `A ≠ 0` and
`B ≠ 0`, then self-attention `X ↦ selfAttention A B X` is not `K`-Lipschitz for the sup norm,
whatever `K`. -/
theorem not_lipschitzWith_selfAttention [Fintype e] (hn : 2 ≤ Fintype.card n)
    {A : Matrix d d ℝ} {B : Matrix d e ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (K : NNReal) :
    ¬ LipschitzWith K (selfAttention (n := n) A B) := by
  classical
  -- Self-attention is dot-product attention with `W_Q = √(card d) A`, `W_K = 1` and `W_V = B`.
  have hd : Nonempty d := ⟨(Function.ne_iff.1 hA).choose⟩
  have hs : √(Fintype.card d : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast Fintype.card_pos)
  have hQK : (√(Fintype.card d : ℝ) • A) * (1 : Matrix d d ℝ)ᵀ ≠ 0 := by
    rwa [transpose_one, mul_one, smul_ne_zero_iff_right hs]
  have h : (fun X : n → d → ℝ ↦ attention (fun i ↦ X i ᵥ* (√(Fintype.card d : ℝ) • A))
      (fun i ↦ X i ᵥ* (1 : Matrix d d ℝ)) fun i ↦ X i ᵥ* B) = selfAttention A B := by
    funext X
    rw [attention_vecMul_eq_selfAttention, transpose_one, mul_one, smul_smul,
      inv_mul_cancel₀ hs, one_smul]
  rw [← h]
  exact not_lipschitzWith_attention_vecMul hn hQK hB K

/-! ### The Lipschitz cases for arbitrary norms -/

section Lipschitz

variable [Finite e] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Lipschitz criterion for dot-product self-attention.** The linear coordinates `u` and `v`
allow any norms on the input and output token arrays. A global Lipschitz constant exists exactly
when there is at most one token, the score form is zero, or the value matrix is zero. -/
theorem exists_lipschitzWith_selfAttention_iff (A : Matrix d d ℝ) (B : Matrix d e ℝ)
    (u : E ≃ₗ[ℝ] (n → d → ℝ)) (v : (n → e → ℝ) ≃ₗ[ℝ] F) :
    (∃ K, LipschitzWith K (fun x ↦ v (selfAttention A B (u x)))) ↔
      Subsingleton n ∨ A = 0 ∨ B = 0 := by
  cases nonempty_fintype e
  have := u.symm.finiteDimensional
  have := v.finiteDimensional
  constructor
  · rintro ⟨K, hK⟩
    by_contra! h
    obtain ⟨hn, hA, hB⟩ := h
    -- Pull a putative bound back to the sup norms on both arrays.
    have hL := v.symm.toContinuousLinearEquiv.lipschitzWith.comp
      (hK.comp u.symm.toContinuousLinearEquiv.lipschitzWith)
    simp only [LinearEquiv.coe_toContinuousLinearEquiv', Function.comp_def,
      LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply] at hL
    exact not_lipschitzWith_selfAttention (Fintype.one_lt_card_iff_nontrivial.mpr hn) hA hB _ hL
  · intro h
    -- In each exceptional case the result is unchanged by setting the score form to zero.
    have heq : selfAttention (n := n) A B = selfAttention 0 B := by
      rcases h with hn | rfl | rfl
      · funext X i
        simp [selfAttention_def]
      · rfl
      · funext X
        simp
    let avg : (n → d → ℝ) →L[ℝ] n → d → ℝ := ContinuousLinearMap.pi fun _ ↦
      (Fintype.card n : ℝ)⁻¹ • ∑ j : n, ContinuousLinearMap.proj j
    have hlin : selfAttention (n := n) 0 B = vecMulRowsCLM B ∘ avg := by
      funext X i
      simp [avg, selfAttention_def, attentionMean_zero]
    rw [heq, hlin]
    have hL := v.toContinuousLinearEquiv.lipschitzWith.comp
      (((vecMulRowsCLM B).lipschitzWith.comp avg.lipschitzWith).comp
        u.toContinuousLinearEquiv.lipschitzWith)
    exact ⟨_, by simpa only [LinearEquiv.coe_toContinuousLinearEquiv', Function.comp_def] using hL⟩

/-- **Lipschitz criterion for scaled dot-product self-attention.** With at least two tokens and
nonzero value matrix, it is the product `WQ * WKᵀ` that must vanish, not necessarily either
factor. This holds for arbitrary norms, including when the key dimension is zero. -/
theorem exists_lipschitzWith_attention_vecMul_iff {k : Type*} [Fintype k]
    (WQ WK : Matrix d k ℝ) (WV : Matrix d e ℝ)
    (u : E ≃ₗ[ℝ] (n → d → ℝ)) (v : (n → e → ℝ) ≃ₗ[ℝ] F) :
    (∃ K, LipschitzWith K (fun x ↦ v (attention (fun i ↦ u x i ᵥ* WQ)
      (fun i ↦ u x i ᵥ* WK) (fun i ↦ u x i ᵥ* WV)))) ↔
      Subsingleton n ∨ WQ * WKᵀ = 0 ∨ WV = 0 := by
  simp_rw [attention_vecMul_eq_selfAttention]
  rw [exists_lipschitzWith_selfAttention_iff]
  by_cases h : WQ * WKᵀ = 0
  · simp [h]
  have : Nonempty k := nonempty_of_mul_ne_zero h
  have hs : √(Fintype.card k : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast Fintype.card_pos)
  rw [smul_eq_zero_iff_right (inv_ne_zero hs)]

end Lipschitz

end TauCeti
