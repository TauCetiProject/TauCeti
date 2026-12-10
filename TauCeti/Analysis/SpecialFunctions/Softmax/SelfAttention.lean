/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Softmax.Basic
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Matrix.ContinuousBilinearForm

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
`x_j = 0` otherwise, the weights of row `0` are uniform and
`Cov_0 = r² (N - 1) / N² u uᵀ`. This is the mechanism behind the failure of the Lipschitz property
of dot-product self-attention when there are at least two tokens and `A` and `B` are nonzero.

## Main definitions

* `TauCeti.selfAttentionProbs`: the weights `P_i· = softmax (j ↦ x_iᵀ A x_j)`.
* `TauCeti.attentionMean`: the weighted mean `μ_i = Σ_j P_ij x_j` of the tokens.
* `TauCeti.selfAttention`: self-attention, row `i` being `μ_iᵀ B = Σ_j P_ij x_jᵀ B`.
* `TauCeti.weightedCovariance`: the covariance `Σ_j p_j x_j x_jᵀ - μ μᵀ`, `μ = Σ_j p_j x_j`, of
  the tokens under arbitrary weights `p`.
* `TauCeti.attentionCovariance`: the covariance `Σ_j P_ij x_j x_jᵀ - μ_i μ_iᵀ` under the
  self-attention weights of row `i`.

## Main results

* `TauCeti.vecMul_weightedCovariance`, `TauCeti.vecMul_attentionCovariance`:
  `uᵀ Cov_i = Σ_j P_ij (uᵀ x_j) (x_j - μ_i)ᵀ`.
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

/-- The covariance matrix `Σ_j p_j x_j x_jᵀ - μ μᵀ` of the rows `x_j` of `X` under the weights
`p`, where `μ = Σ_j p_j x_j`. -/
def weightedCovariance (p : n → ℝ) (X : n → d → ℝ) : Matrix d d ℝ :=
  ∑ j, p j • vecMulVec (X j) (X j) - vecMulVec (∑ j, p j • X j) (∑ j, p j • X j)

/-- The covariance matrix `Σ_j P_ij x_j x_jᵀ - μ_i μ_iᵀ` of the rows of `X` under the
self-attention weights of row `i`. -/
def attentionCovariance (A : Matrix d d ℝ) (X : n → d → ℝ) (i : n) : Matrix d d ℝ :=
  weightedCovariance (selfAttentionProbs A X i) X

/-! ### Weighted covariance -/

section WeightedCovariance

variable (p : n → ℝ) (X : n → d → ℝ)

omit [Fintype d] in
/-- The weighted covariance matrix is `Σ_j p_j x_j x_jᵀ - μ μᵀ` with `μ = Σ_j p_j x_j`. -/
theorem weightedCovariance_def :
    weightedCovariance p X =
      ∑ j, p j • vecMulVec (X j) (X j) - vecMulVec (∑ j, p j • X j) (∑ j, p j • X j) := by
  rw [weightedCovariance.eq_def]

omit [Fintype d] in
/-- The entries of the weighted covariance matrix: `Cov a b = Σ_j p_j x_ja x_jb - μ_a μ_b`. -/
@[simp]
theorem weightedCovariance_apply (a b : d) :
    weightedCovariance p X a b =
      ∑ j, p j * X j a * X j b - (∑ j, p j • X j) a * (∑ j, p j • X j) b := by
  simp [weightedCovariance_def, Matrix.sum_apply, vecMulVec_apply, mul_assoc]

/-- The weighted covariance matrix applied to a row vector `u`:
`uᵀ Cov = Σ_j p_j (uᵀ x_j) (x_j - μ)ᵀ`. -/
theorem vecMul_weightedCovariance (u : d → ℝ) :
    u ᵥ* weightedCovariance p X = ∑ j, (p j * (u ⬝ᵥ X j)) • (X j - ∑ l, p l • X l) := by
  simp only [weightedCovariance_def, vecMul_sub, vecMul_sum, vecMul_smul, vecMul_vecMulVec,
    smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul]
  congr 2
  rw [dotProduct_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [dotProduct_smul, smul_eq_mul, mul_comm]

end WeightedCovariance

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

/-- When the query row `x_i` is zero, every score of row `i` is zero and the self-attention weights
of row `i` are uniform. -/
theorem selfAttentionProbs_of_eq_zero (h : X i = 0) :
    selfAttentionProbs A X i = fun _ ↦ (Fintype.card n : ℝ)⁻¹ := by
  simp [selfAttentionProbs_def, h]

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
  rw [attentionCovariance.eq_def, weightedCovariance_def, attentionMean_def]

/-- The entries of the covariance matrix: `Cov_i a b = Σ_j P_ij x_ja x_jb - μ_ia μ_ib`. -/
@[simp]
theorem attentionCovariance_apply (a b : d) :
    attentionCovariance A X i a b = ∑ j, selfAttentionProbs A X i j * X j a * X j b -
      attentionMean A X i a * attentionMean A X i b := by
  rw [attentionCovariance.eq_def, weightedCovariance_apply, attentionMean_def]

/-- The covariance matrix applied to a row vector `u`:
`uᵀ Cov_i = Σ_j P_ij (uᵀ x_j) (x_j - μ_i)ᵀ`. -/
theorem vecMul_attentionCovariance (u : d → ℝ) :
    u ᵥ* attentionCovariance A X i =
      ∑ j, (selfAttentionProbs A X i j * (u ⬝ᵥ X j)) • (X j - attentionMean A X i) := by
  rw [attentionCovariance.eq_def, vecMul_weightedCovariance, attentionMean_def]

end Basic

/-! ### The derivative -/

section Deriv

/-- The self-attention weights of row `i` have a derivative: in the direction `H` it is the
softmax Jacobian applied to the derivative `h_iᵀ A x_j + x_iᵀ A h_j` of the scores. -/
private theorem hasFDerivAt_selfAttentionProbs [DecidableEq n] (A : Matrix d d ℝ)
    (X : n → d → ℝ) (i : n) :
    ∃ L : (n → d → ℝ) →L[ℝ] n → ℝ, HasFDerivAt (fun X ↦ selfAttentionProbs A X i) L X ∧
      ∀ H, L H = softmaxJacobian (selfAttentionProbs A X i) *ᵥ
        fun j ↦ H i ⬝ᵥ A *ᵥ X j + X i ⬝ᵥ A *ᵥ H j := by
  classical
  have hS := fun j ↦ A.toContinuousLinearMap₂'.hasFDerivAt_of_bilinear
    (hasFDerivAt_apply (𝕜 := ℝ) i X) (hasFDerivAt_apply (𝕜 := ℝ) j X)
  have hf : (fun X ↦ selfAttentionProbs A X i) =
      softmax ∘ fun X : n → d → ℝ ↦ fun j ↦ A.toContinuousLinearMap₂' (X i) (X j) := by
    funext X
    simp [selfAttentionProbs_def]
  refine ⟨_, hf ▸ (hasFDerivAt_softmax _).comp X (hasFDerivAt_pi.2 hS), fun H ↦ ?_⟩
  simp [selfAttentionProbs_def, add_comm]

/-- One row of the weighted mean has a derivative, given in covariance form. -/
private theorem hasFDerivAt_attentionMean_row (A : Matrix d d ℝ) (X : n → d → ℝ) (i : n) :
    ∃ L : (n → d → ℝ) →L[ℝ] d → ℝ, HasFDerivAt (fun X ↦ attentionMean A X i) L X ∧
      ∀ H, L H = ∑ j, selfAttentionProbs A X i j • H j +
        H i ᵥ* A ᵥ* attentionCovariance A X i +
        ∑ j, (selfAttentionProbs A X i j * X i ⬝ᵥ A *ᵥ H j) • (X j - attentionMean A X i) := by
  classical
  obtain ⟨L, hL, hLH⟩ := hasFDerivAt_selfAttentionProbs A X i
  have h := HasFDerivAt.fun_sum (u := Finset.univ)
    (A := fun j (X : n → d → ℝ) ↦ selfAttentionProbs A X i j • X j) fun j _ ↦
      ((hasFDerivAt_apply (𝕜 := ℝ) j _).comp X hL).fun_smul (hasFDerivAt_apply (𝕜 := ℝ) j X)
  have hf : (fun X ↦ attentionMean A X i) = fun X ↦ ∑ j, selfAttentionProbs A X i j • X j :=
    funext fun X ↦ attentionMean_def A X i
  refine ⟨_, hf ▸ h, fun H ↦ ?_⟩
  -- The product rule: `Σ_j P_ij h_j + Σ_j (dP_i H)_j x_j`.
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Function.comp_apply, hLH, Finset.sum_add_distrib]
  -- The centring identity and the covariance.
  rw [sum_softmaxJacobian_mulVec_smul, ← attentionMean_def, vecMul_attentionCovariance]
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
