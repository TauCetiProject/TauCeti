/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.MaxAbsRowSum
public import TauCeti.Analysis.SpecialFunctions.Softmax.Basic
public import TauCeti.Analysis.SpecialFunctions.Softmax.GaussianWeights
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import TauCeti.Algebra.BigOperators.Module
import TauCeti.Analysis.Calculus.FDeriv.Matrix

/-!
# L2 self-attention with tied query and key weights

L2 self-attention replaces the dot-product scores of attention by negated squared distances. For
a sequence of tokens, the rows `x_j` of `X : n → d → ℝ`, and a tied query-key matrix
`W : Matrix d k ℝ` with `m = card k` columns, the weights of row `i` are
`P_i· = softmax (j ↦ -‖(x_i - x_j)ᵀ W‖² / √m)`, with the Euclidean norm on `k → ℝ`, and the head
sends `X` to `P X A` with `A = W Wᵀ / √m`. Several heads are combined by multiplying each head
by a value matrix `W_V^h`, concatenating the results and multiplying by an output matrix `W_O`.

Unlike dot-product self-attention, this map is Lipschitz for the sup norm, with a constant that
grows like `log N` in the number `N` of tokens (Kim–Papamakarios–Mnih, Theorem 3.2). This file
sets up the maps and proves that bound. The derivative of the head is computed in covariance
form. Its covariance and cross terms are `2 h_iᵀ A Cov_i A` and
`2 Σ_j P_ij h_jᵀ A (x_i - x_j)(x_j - μ_i)ᵀ A` (notation below). The largest absolute row sum
`‖·‖∞` (`Matrix.maxAbsRowSum`) of the matrix `A Cov_i A`, and the `P_ij`-weighted mean over `j`
of that of `A (x_j - μ_i)(x_i - x_j)ᵀ A`, are each at most `‖W‖∞ ‖Wᵀ‖∞` times the weighted
mean `Σ_j P_ij (x_i - x_j)ᵀ A (x_i - x_j)` of the scaled squared distances. These are the
squared distances `‖y_i - y_j‖²` of the scaled projected tokens `y_j = x_jᵀ W / m^{1/4}`, and
by the Gaussian-weight bound `TauCeti.sum_exp_neg_div_mul_le` their weighted mean is at most
`c` whenever `N - 1 ≤ c e^{c + 1}`. So each of the two terms has sup norm at most
`2c ‖W‖∞ ‖Wᵀ‖∞ ‖H‖`, and for `N ≥ 1` the head has derivative of sup-norm operator norm at most
`(4c + 1/√m) ‖W‖∞ ‖Wᵀ‖∞`; assembling the heads costs
`‖W_Oᵀ‖∞ max_h ‖(W_V^h)ᵀ‖∞`, and the mean value inequality turns the derivative bound into a
Lipschitz constant. For `N = 0` the maps are constant; the bounds are stated for the nonnegative
part (`Real.toNNReal`) of these constants, so that they hold for every `N`.

With `μ_i = Σ_j P_ij x_j` the mean of the tokens under the weights of row `i`, the derivative of
the head in the direction `H` (rows `h_j`) is, in row `i`, the row vector
`(Σ_j P_ij h_jᵀ + 2 h_iᵀ A Cov_i + 2 Σ_j P_ij (h_jᵀ A (x_i - x_j)) (x_j - μ_i)ᵀ) A`, where
`h_iᵀ A Cov_i = Σ_j P_ij (h_iᵀ A (x_j - μ_i)) (x_j - μ_i)ᵀ` is the covariance of the tokens
under the weights of row `i` applied to `h_iᵀ A`. As a Jacobian acting on column vectors, the
block of row `i` with respect to `x_i` is `2 A Cov_i A + P_ii A`, and with respect to `x_j`,
`j ≠ i`, it is `2 P_ij A (x_j - μ_i) (x_i - x_j)ᵀ A + P_ij A`.

## Main definitions

* `TauCeti.l2AttentionProbs`: the weights `P_i· = softmax (j ↦ -‖(x_i - x_j)ᵀ W‖² / √m)`.
* `TauCeti.l2AttentionMatrix`: the matrix `A = W Wᵀ / √m`.
* `TauCeti.l2AttentionMean`: the weighted mean `μ_i = Σ_j P_ij x_j` of the tokens.
* `TauCeti.l2AttentionHead`: the head, row `i` being `μ_iᵀ A = Σ_j P_ij x_jᵀ A`.
* `TauCeti.l2MultiHeadAttention`: the multi-head map
  `X ↦ [f¹(X) W_V¹, …, f^H(X) W_V^H] W_O`, with `f^h` the head of `W_Q^h`.
* `TauCeti.l2AttentionMeanDeriv`, `TauCeti.l2AttentionHeadDeriv`: the derivatives of the weighted
  mean and of the head, as explicit continuous linear maps in covariance form.
* `TauCeti.multiHeadCombine`: the continuous linear map assembling multi-head attention from the
  outputs of its heads.
* `TauCeti.l2MultiHeadAttentionBound`: the Lipschitz bound as a function of token count `N`,
  with `c = gaussianWeightBound N`, the least admissible parameter for `N ≥ 1`. For points of
  a nontrivial real normed space this is the sharp Gaussian second-moment bound by
  `TauCeti.isGreatest_range_sum_exp_neg_norm_sub_sq_div_mul`.

## Main results

* `TauCeti.l2AttentionProbs_eq_softmax`: the scores are the quadratic form of `A`,
  `‖(x_i - x_j)ᵀ W‖² / √m = (x_i - x_j)ᵀ A (x_i - x_j)`.
* `TauCeti.sum_l2AttentionProbs_mul_le`: the second moment
  `Σ_j P_ij (x_i - x_j)ᵀ A (x_i - x_j)` is at most `c` whenever `N - 1 ≤ c e^{c + 1}`.
* `TauCeti.hasFDerivAt_l2AttentionMean`, `TauCeti.hasFDerivAt_l2AttentionHead`,
  `TauCeti.hasFDerivAt_l2MultiHeadAttention`: the derivatives of the weighted mean, of the head
  and of the multi-head map.
* `TauCeti.fderiv_l2AttentionMean_apply`, `TauCeti.fderiv_l2AttentionHead_apply`,
  `TauCeti.fderiv_l2MultiHeadAttention_apply`: the same derivatives evaluated in a direction.
* `TauCeti.maxAbsRowSum_l2AttentionMatrix_le`, `TauCeti.maxAbsRowSum_l2AttentionMatrix_mul_mul_le`:
  `‖A‖∞ ≤ ‖W‖∞ ‖Wᵀ‖∞ / √m` and `‖A K A‖∞ ≤ ‖W‖∞ ‖Wᵀ K W‖∞ ‖Wᵀ‖∞ / m`.
* `TauCeti.nnNorm_l2AttentionHeadDeriv_le`: whenever `N - 1 ≤ c e^{c + 1}`, the derivative of the
  head has sup-norm operator norm at most the nonnegative part of `(4c + 1/√m) ‖W‖∞ ‖Wᵀ‖∞`, which
  for `N ≥ 1` is that constant itself.
* `TauCeti.nnNorm_multiHeadCombine_le`, `TauCeti.nnNorm_fderiv_l2MultiHeadAttention_le`: the
  corresponding bounds for the assembly of the heads and for the multi-head map.
* `TauCeti.lipschitzWith_l2MultiHeadAttention`: whenever `N - 1 ≤ c e^{c + 1}`, multi-head L2
  self-attention is Lipschitz for the sup norm, with constant the nonnegative part of
  `(4c + 1/√m) ‖W_Oᵀ‖∞ max_h ‖W_Q^h‖∞ ‖(W_Q^h)ᵀ‖∞ max_h ‖(W_V^h)ᵀ‖∞`.
* `TauCeti.lipschitzWith_l2MultiHeadAttention_bound` takes `c = gaussianWeightBound N` without
  a side condition, including for the empty token type.
* `TauCeti.tendsto_gaussianWeightBound_sub_log_sub_log_log` gives the expansion
  `c = log N - log (log N) - 1 + o(1)`.
* `TauCeti.tendsto_l2MultiHeadAttentionBound_sub` gives the corresponding expansion for the
  whole bound at fixed weights. This concerns an upper bound, not the optimal Lipschitz
  constant of the attention map.

## References

* H. Kim, G. Papamakarios and A. Mnih, *The Lipschitz constant of self-attention*, ICML 2021,
  arXiv:2006.04710, Section 3.2 (the definition of L2 multi-head self-attention and Theorem 3.2)
  and Appendix F (equations (25) and (26) for the derivative of the head, Lemma F.2 for the second
  moment of the weights and the inverse of `c ↦ c * exp (c + 1)`, Lemmas F.3 and F.4 and
  inequality (33) for the bound on the derivative of the head, and
  Appendix F.2.1 for the multi-head bound).
-/

public section

noncomputable section

namespace TauCeti

open Matrix

variable {n d k e η : Type*} [Fintype n] [Fintype d] [Fintype k]

/-! ### Definitions -/

/-- The weights of L2 self-attention with tied query-key matrix `W`: row `i` is the softmax of the
negated scaled squared distances `j ↦ -‖(x_i - x_j)ᵀ W‖² / √(card k)`, the squared Euclidean norm
being written as a dot product. -/
def l2AttentionProbs (W : Matrix d k ℝ) (X : n → d → ℝ) (i : n) : n → ℝ :=
  softmax fun j ↦ -((X i - X j) ᵥ* W ⬝ᵥ (X i - X j) ᵥ* W) / √(Fintype.card k : ℝ)

/-- The matrix `A = W Wᵀ / √(card k)` by which the head of L2 self-attention multiplies the
weighted mean of the tokens. -/
def l2AttentionMatrix (W : Matrix d k ℝ) : Matrix d d ℝ :=
  (√(Fintype.card k : ℝ))⁻¹ • (W * Wᵀ)

/-- The mean `μ_i = Σ_j P_ij x_j` of the rows of `X` under the L2 attention weights of row `i`. -/
def l2AttentionMean (W : Matrix d k ℝ) (X : n → d → ℝ) (i : n) : d → ℝ :=
  ∑ j, l2AttentionProbs W X i j • X j

/-- The head of L2 self-attention: row `i` is `μ_iᵀ A = Σ_j P_ij x_jᵀ A`, with
`A = l2AttentionMatrix W`; as a matrix, the head is `P X A`. -/
def l2AttentionHead (W : Matrix d k ℝ) (X : n → d → ℝ) (i : n) : d → ℝ :=
  l2AttentionMean W X i ᵥ* l2AttentionMatrix W

/-- Multi-head L2 self-attention with heads indexed by `η`, tied query-key matrices `WQ h`, value
matrices `WV h` and output matrix `WO`: row `i` is the concatenation over `h` of the rows
`(f^h(X))_iᵀ WV h`, with `f^h = l2AttentionHead (WQ h)`, multiplied by `WO`. -/
def l2MultiHeadAttention [Fintype η] (WQ WV : η → Matrix d k ℝ) (WO : Matrix (η × k) e ℝ)
    (X : n → d → ℝ) (i : n) : e → ℝ :=
  (fun p : η × k ↦ (l2AttentionHead (WQ p.1) X i ᵥ* WV p.1) p.2) ᵥ* WO

/-! ### Basic API -/

section Basic

variable (W : Matrix d k ℝ) (X : n → d → ℝ) (i : n)

/-- The L2 attention weights are the softmax of the negated scaled squared distances. -/
theorem l2AttentionProbs_def :
    l2AttentionProbs W X i =
      softmax fun j ↦ -((X i - X j) ᵥ* W ⬝ᵥ (X i - X j) ᵥ* W) / √(Fintype.card k : ℝ) := by
  rw [l2AttentionProbs.eq_def]

omit [Fintype d] in
/-- `A = W Wᵀ / √(card k)`. -/
theorem l2AttentionMatrix_def : l2AttentionMatrix W = (√(Fintype.card k : ℝ))⁻¹ • (W * Wᵀ) := by
  rw [l2AttentionMatrix.eq_def]

omit [Fintype d] in
/-- The matrix `A = W Wᵀ / √(card k)` is symmetric. -/
theorem isSymm_l2AttentionMatrix : (l2AttentionMatrix W).IsSymm := by
  rw [IsSymm, l2AttentionMatrix_def, transpose_smul, transpose_mul, transpose_transpose]

omit [Fintype d] in
/-- The matrix `A = W Wᵀ / √(card k)` is its own transpose. -/
@[simp]
theorem transpose_l2AttentionMatrix : (l2AttentionMatrix W)ᵀ = l2AttentionMatrix W :=
  (isSymm_l2AttentionMatrix W).eq

/-- The bilinear form of `A = W Wᵀ / √(card k)`: `uᵀ A v = (uᵀ W) ⬝ (vᵀ W) / √(card k)`. -/
theorem dotProduct_l2AttentionMatrix_mulVec (u v : d → ℝ) :
    u ⬝ᵥ l2AttentionMatrix W *ᵥ v = (u ᵥ* W ⬝ᵥ v ᵥ* W) / √(Fintype.card k : ℝ) := by
  rw [l2AttentionMatrix_def, smul_mulVec, dotProduct_smul, dotProduct_mulVec, ← vecMul_vecMul,
    ← dotProduct_mulVec, mulVec_transpose, smul_eq_mul, inv_mul_eq_div]

/-- The scores of L2 self-attention are the quadratic form of `A`: the weights of row `i` are the
softmax of `j ↦ -(x_i - x_j)ᵀ A (x_i - x_j)`. -/
theorem l2AttentionProbs_eq_softmax :
    l2AttentionProbs W X i =
      softmax fun j ↦ -((X i - X j) ⬝ᵥ l2AttentionMatrix W *ᵥ (X i - X j)) := by
  simp only [l2AttentionProbs_def, dotProduct_l2AttentionMatrix_mulVec, neg_div]

/-- Every L2 attention weight is positive. -/
theorem l2AttentionProbs_pos (j : n) : 0 < l2AttentionProbs W X i j := by
  rw [l2AttentionProbs_def]
  exact softmax_pos _ j

/-- The L2 attention weights of each row sum to one. -/
@[simp]
theorem sum_l2AttentionProbs : ∑ j, l2AttentionProbs W X i j = 1 := by
  have : Nonempty n := ⟨i⟩
  rw [l2AttentionProbs_def, sum_softmax]

/-- The weighted mean of the tokens is `Σ_j P_ij x_j`. -/
theorem l2AttentionMean_def : l2AttentionMean W X i = ∑ j, l2AttentionProbs W X i j • X j := by
  rw [l2AttentionMean.eq_def]

/-- Row `i` of the head is `μ_iᵀ A`. -/
theorem l2AttentionHead_def :
    l2AttentionHead W X i = l2AttentionMean W X i ᵥ* l2AttentionMatrix W := by
  rw [l2AttentionHead.eq_def]

/-- Row `i` of the head is `Σ_j P_ij x_jᵀ A`. -/
theorem l2AttentionHead_apply :
    l2AttentionHead W X i = ∑ j, l2AttentionProbs W X i j • (X j ᵥ* l2AttentionMatrix W) := by
  simp only [l2AttentionHead_def, l2AttentionMean_def, sum_vecMul, smul_vecMul]

/-- Row `i` of multi-head L2 self-attention is the concatenation of the rows
`(f^h(X))_iᵀ WV h` multiplied by `WO`. -/
theorem l2MultiHeadAttention_def [Fintype η] (WQ WV : η → Matrix d k ℝ)
    (WO : Matrix (η × k) e ℝ) :
    l2MultiHeadAttention WQ WV WO X i =
      (fun p : η × k ↦ (l2AttentionHead (WQ p.1) X i ᵥ* WV p.1) p.2) ᵥ* WO := by
  rw [l2MultiHeadAttention.eq_def]

/-- **The second moment of the L2 attention weights.** The mean under the weights of row `i` of
the scaled squared distances `(x_i - x_j)ᵀ A (x_i - x_j) = ‖(x_i - x_j)ᵀ W‖² / √(card k)` is at
most `c` whenever `card n - 1 ≤ c e^{c + 1}`. These distances are the squared distances of the
points `y_j = x_jᵀ W / (card k)^{1/4}`, so this is the Gaussian-weight bound for those points. -/
theorem sum_l2AttentionProbs_mul_le {c : ℝ}
    (hc : (Fintype.card n : ℝ) - 1 ≤ c * Real.exp (c + 1)) :
    ∑ j, l2AttentionProbs W X i j * ((X i - X j) ⬝ᵥ l2AttentionMatrix W *ᵥ (X i - X j)) ≤ c := by
  simpa only [l2AttentionProbs_eq_softmax, softmax_apply] using
    sum_exp_neg_div_mul_le (z := fun j ↦ (X i - X j) ⬝ᵥ l2AttentionMatrix W *ᵥ (X i - X j))
      (i := i) (by simp) hc

end Basic

/-! ### The derivative -/

section Deriv

/-- The derivative of the weighted mean `l2AttentionMean W` at `X`, in covariance form: in the
direction `H` (rows `h_j`), row `i` is `Σ_j P_ij h_j + 2 Σ_j P_ij (h_iᵀ A (x_j - μ_i)) (x_j - μ_i)
+ 2 Σ_j P_ij (h_jᵀ A (x_i - x_j)) (x_j - μ_i)` (`TauCeti.hasFDerivAt_l2AttentionMean`). -/
def l2AttentionMeanDeriv (W : Matrix d k ℝ) (X : n → d → ℝ) : (n → d → ℝ) →L[ℝ] n → d → ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H i ↦ ∑ j, l2AttentionProbs W X i j • H j +
        (2 : ℝ) • ∑ j, (l2AttentionProbs W X i j *
          (H i ⬝ᵥ l2AttentionMatrix W *ᵥ (X j - l2AttentionMean W X i))) •
            (X j - l2AttentionMean W X i) +
        (2 : ℝ) • ∑ j, (l2AttentionProbs W X i j * (H j ⬝ᵥ l2AttentionMatrix W *ᵥ (X i - X j))) •
            (X j - l2AttentionMean W X i)
      map_add' := fun H G ↦ by
        funext i
        simp only [Pi.add_apply, add_dotProduct, mul_add, add_smul, smul_add,
          Finset.sum_add_distrib]
        abel
      map_smul' := fun c H ↦ by
        funext i
        simp only [Pi.smul_apply, smul_dotProduct, smul_eq_mul, RingHom.id_apply, smul_add,
          Finset.smul_sum, smul_smul, mul_left_comm c, mul_comm c (l2AttentionProbs W X i _)] }

/-- Row `i` of the derivative of the weighted mean in the direction `H`, in covariance form. -/
@[simp]
theorem l2AttentionMeanDeriv_apply (W : Matrix d k ℝ) (X H : n → d → ℝ) (i : n) :
    l2AttentionMeanDeriv W X H i = ∑ j, l2AttentionProbs W X i j • H j +
      (2 : ℝ) • ∑ j, (l2AttentionProbs W X i j *
        (H i ⬝ᵥ l2AttentionMatrix W *ᵥ (X j - l2AttentionMean W X i))) •
          (X j - l2AttentionMean W X i) +
      (2 : ℝ) • ∑ j, (l2AttentionProbs W X i j * (H j ⬝ᵥ l2AttentionMatrix W *ᵥ (X i - X j))) •
          (X j - l2AttentionMean W X i) := by
  simp only [l2AttentionMeanDeriv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk]

/-- The derivative of the head `l2AttentionHead W` at `X`: row `i` of its value at `H` is row `i`
of `l2AttentionMeanDeriv W X H` multiplied by `A` (`TauCeti.hasFDerivAt_l2AttentionHead`). -/
def l2AttentionHeadDeriv (W : Matrix d k ℝ) (X : n → d → ℝ) : (n → d → ℝ) →L[ℝ] n → d → ℝ :=
  ContinuousLinearMap.pi fun i ↦
    (LinearMap.toContinuousLinearMap (l2AttentionMatrix W).vecMulLinear).comp
      ((ContinuousLinearMap.proj i).comp (l2AttentionMeanDeriv W X))

/-- Row `i` of the derivative of the head in the direction `H` is that of the weighted mean
multiplied by `A`. -/
@[simp]
theorem l2AttentionHeadDeriv_apply (W : Matrix d k ℝ) (X H : n → d → ℝ) (i : n) :
    l2AttentionHeadDeriv W X H i = l2AttentionMeanDeriv W X H i ᵥ* l2AttentionMatrix W := by
  simp [l2AttentionHeadDeriv, -l2AttentionMeanDeriv_apply]

/-- The continuous linear map assembling multi-head attention from the outputs `Y h` of its
heads: row `i` of the result is the concatenation over `h` of the rows `(Y h)_iᵀ WV h`,
multiplied by `WO`. -/
def multiHeadCombine [Fintype η] (WV : η → Matrix d k ℝ) (WO : Matrix (η × k) e ℝ) :
    (η → n → d → ℝ) →L[ℝ] n → e → ℝ :=
  LinearMap.toContinuousLinearMap <| LinearMap.pi fun i ↦ WO.vecMulLinear ∘ₗ
    LinearMap.pi fun p : η × k ↦
      LinearMap.proj p.2 ∘ₗ (WV p.1).vecMulLinear ∘ₗ LinearMap.proj i ∘ₗ LinearMap.proj p.1

/-- Row `i` of `multiHeadCombine WV WO Y` is `(fun (h, a) ↦ ((Y h)_iᵀ WV h)_a) ᵥ* WO`. -/
@[simp]
theorem multiHeadCombine_apply [Fintype η] (WV : η → Matrix d k ℝ) (WO : Matrix (η × k) e ℝ)
    (Y : η → n → d → ℝ) (i : n) :
    multiHeadCombine WV WO Y i = (fun p : η × k ↦ (Y p.1 i ᵥ* WV p.1) p.2) ᵥ* WO := by
  simp only [multiHeadCombine, LinearMap.coe_toContinuousLinearMap', LinearMap.pi_apply,
    LinearMap.comp_apply, vecMulLinear_apply]
  refine congrArg (· ᵥ* WO) (funext fun p ↦ ?_)
  simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, vecMulLinear_apply]

omit [Fintype n] in
/-- The score `X ↦ -(x_i - x_j)ᵀ A (x_i - x_j)` is differentiable. -/
private theorem differentiableAt_l2AttentionScore [Finite n] (W : Matrix d k ℝ)
    (X : n → d → ℝ) (i j : n) :
    DifferentiableAt ℝ
      (fun X : n → d → ℝ ↦ -((X i - X j) ⬝ᵥ l2AttentionMatrix W *ᵥ (X i - X j))) X := by
  cases nonempty_fintype n
  have hD : DifferentiableAt ℝ (fun X : n → d → ℝ ↦ X i - X j) X := by fun_prop
  have hA : ∀ a b, DifferentiableAt ℝ (fun _ : n → d → ℝ ↦ l2AttentionMatrix W a b) X :=
    fun _ _ ↦ differentiableAt_const _
  simp only [dotProduct]
  refine (DifferentiableAt.fun_sum fun a _ ↦ ?_).fun_neg
  exact (differentiableAt_pi.1 hD a).mul (differentiableAt_pi.1 (differentiableAt_mulVec hA hD) a)

omit [Fintype n] in
/-- The derivative of the score `X ↦ -(x_i - x_j)ᵀ A (x_i - x_j)` in the direction `H` is
`-2 (x_i - x_j)ᵀ A (h_i - h_j)`. -/
private theorem fderiv_l2AttentionScore_apply [Finite n] (W : Matrix d k ℝ) (X H : n → d → ℝ)
    (i j : n) :
    fderiv ℝ (fun X : n → d → ℝ ↦ -((X i - X j) ⬝ᵥ l2AttentionMatrix W *ᵥ (X i - X j))) X H =
      -2 * ((X i - X j) ⬝ᵥ l2AttentionMatrix W *ᵥ (H i - H j)) := by
  cases nonempty_fintype n
  let D : (n → d → ℝ) →L[ℝ] d → ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ d → ℝ) i -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ d → ℝ) j
  have hD (Y : n → d → ℝ) : D Y = Y i - Y j := by
    simp [D]
  have hA : ∀ a b, DifferentiableAt ℝ (fun _ : n → d → ℝ ↦ l2AttentionMatrix W a b) X :=
    fun _ _ ↦ differentiableAt_const _
  have hf : (fun X : n → d → ℝ ↦ -((X i - X j) ⬝ᵥ l2AttentionMatrix W *ᵥ (X i - X j))) =
      fun Y ↦ -(D Y ⬝ᵥ l2AttentionMatrix W *ᵥ D Y) := by
    simp only [hD]
  rw [hf, fderiv_fun_neg, neg_apply, IsSymm.fderiv_dotProduct_mulVec_self_apply
    (M := fun _ ↦ l2AttentionMatrix W) (isSymm_l2AttentionMatrix W) hA D.differentiableAt,
    D.fderiv]
  have h0 : (of fun _ _ ↦ 0 : Matrix d d ℝ) = 0 := of_zero
  simp [hD, h0]

/-- **The derivative of the weighted mean in covariance form.** The weighted mean
`l2AttentionMean W` has derivative `l2AttentionMeanDeriv W X` at `X`. -/
theorem hasFDerivAt_l2AttentionMean (W : Matrix d k ℝ) (X : n → d → ℝ) :
    HasFDerivAt (l2AttentionMean W) (l2AttentionMeanDeriv W X) X := by
  classical
  refine hasFDerivAt_pi'.2 fun i ↦ ?_
  have hS (j : n) := (differentiableAt_l2AttentionScore W X i j).hasFDerivAt
  have hP := (hasFDerivAt_softmax
    (fun j ↦ -((X i - X j) ⬝ᵥ l2AttentionMatrix W *ᵥ (X i - X j)))).comp X (hasFDerivAt_pi.2 hS)
  rw [← fderiv_softmax] at hP
  have hf : (fun X ↦ l2AttentionMean W X i) = fun X ↦
      ∑ j, softmax (fun l ↦ -((X i - X l) ⬝ᵥ l2AttentionMatrix W *ᵥ (X i - X l))) j • X j := by
    funext X
    simp only [l2AttentionMean_def, l2AttentionProbs_eq_softmax]
  have h := HasFDerivAt.fun_sum (u := Finset.univ) (A := fun j (X : n → d → ℝ) ↦
      softmax (fun l ↦ -((X i - X l) ⬝ᵥ l2AttentionMatrix W *ᵥ (X i - X l))) j • X j)
    fun j _ ↦ ((hasFDerivAt_apply (𝕜 := ℝ) j _).comp X hP).fun_smul
      (hasFDerivAt_apply (𝕜 := ℝ) j X)
  rw [hf]
  refine h.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  have hsum := sum_softmaxJacobian_mulVec_smul
    (softmax fun j ↦ -((X i - X j) ⬝ᵥ l2AttentionMatrix W *ᵥ (X i - X j)))
    (fun j ↦ -2 * ((X i - X j) ⬝ᵥ l2AttentionMatrix W *ᵥ (H i - H j))) X
  simp only [← l2AttentionProbs_eq_softmax, ← l2AttentionMean_def] at hsum
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_pi', fderiv_softmax_apply, fderiv_l2AttentionScore_apply,
    Function.comp_apply, ← l2AttentionProbs_eq_softmax, Finset.sum_add_distrib, hsum,
    l2AttentionMeanDeriv_apply, add_assoc]
  congr 1
  have hcentre := sum_mul_map_sub_smul_sub_sum_smul (sum_l2AttentionProbs W X i) X
    (toLinearMap₂' ℝ (l2AttentionMatrix W) (H i)) (X i)
  simp only [toLinearMap₂'_apply', ← l2AttentionMean_def] at hcentre
  rw [← hcentre, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, smul_smul, ← add_smul]
  congr 1
  have hA := isSymm_l2AttentionMatrix W
  simp only [mulVec_sub, dotProduct_sub, sub_dotProduct, hA.dotProduct_mulVec_comm (x := X i),
    hA.dotProduct_mulVec_comm (x := X j)]
  ring

/-- The weighted mean of the tokens is differentiable. -/
theorem differentiable_l2AttentionMean (W : Matrix d k ℝ) :
    Differentiable ℝ (l2AttentionMean (n := n) W) := fun X ↦
  (hasFDerivAt_l2AttentionMean W X).differentiableAt

/-- **The derivative of the weighted mean in covariance form.** In the direction `H` (rows `h_j`),
row `i` of the derivative of `l2AttentionMean W` is the row vector
`Σ_j P_ij h_jᵀ + 2 h_iᵀ A Cov_i + 2 Σ_j P_ij (h_jᵀ A (x_i - x_j)) (x_j - μ_i)ᵀ`, where
`h_iᵀ A Cov_i = Σ_j P_ij (h_iᵀ A (x_j - μ_i)) (x_j - μ_i)ᵀ`. -/
theorem fderiv_l2AttentionMean_apply (W : Matrix d k ℝ) (X H : n → d → ℝ) (i : n) :
    fderiv ℝ (l2AttentionMean W) X H i = ∑ j, l2AttentionProbs W X i j • H j +
      (2 : ℝ) • ∑ j, (l2AttentionProbs W X i j *
        (H i ⬝ᵥ l2AttentionMatrix W *ᵥ (X j - l2AttentionMean W X i))) •
          (X j - l2AttentionMean W X i) +
      (2 : ℝ) • ∑ j, (l2AttentionProbs W X i j * (H j ⬝ᵥ l2AttentionMatrix W *ᵥ (X i - X j))) •
          (X j - l2AttentionMean W X i) := by
  rw [(hasFDerivAt_l2AttentionMean W X).fderiv, l2AttentionMeanDeriv_apply]

/-- **The derivative of the head of L2 self-attention.** Each row of the head is the
corresponding row of the weighted mean multiplied by `A`, so the head has derivative
`l2AttentionHeadDeriv W X` at `X`. -/
theorem hasFDerivAt_l2AttentionHead (W : Matrix d k ℝ) (X : n → d → ℝ) :
    HasFDerivAt (l2AttentionHead W) (l2AttentionHeadDeriv W X) X := by
  refine hasFDerivAt_pi'.2 fun i ↦ ?_
  have h : (fun X ↦ l2AttentionHead W X i) =
      LinearMap.toContinuousLinearMap (l2AttentionMatrix W).vecMulLinear ∘
        fun X ↦ l2AttentionMean W X i := by
    funext X
    simp [l2AttentionHead_def]
  rw [h]
  refine ((LinearMap.toContinuousLinearMap _).hasFDerivAt.comp X
    (hasFDerivAt_pi'.1 (hasFDerivAt_l2AttentionMean W X) i)).congr_fderiv
      (ContinuousLinearMap.ext fun H ↦ ?_)
  simp [-l2AttentionMeanDeriv_apply]

/-- The head of L2 self-attention is differentiable. -/
theorem differentiable_l2AttentionHead (W : Matrix d k ℝ) :
    Differentiable ℝ (l2AttentionHead (n := n) W) := fun X ↦
  (hasFDerivAt_l2AttentionHead W X).differentiableAt

/-- **The derivative of the head of L2 self-attention.** In the direction `H` (rows `h_j`), row `i`
of the derivative of `l2AttentionHead W` is the row vector
`(Σ_j P_ij h_jᵀ + 2 h_iᵀ A Cov_i + 2 Σ_j P_ij (h_jᵀ A (x_i - x_j)) (x_j - μ_i)ᵀ) A`. -/
theorem fderiv_l2AttentionHead_apply (W : Matrix d k ℝ) (X H : n → d → ℝ) (i : n) :
    fderiv ℝ (l2AttentionHead W) X H i = (∑ j, l2AttentionProbs W X i j • H j +
      (2 : ℝ) • ∑ j, (l2AttentionProbs W X i j *
        (H i ⬝ᵥ l2AttentionMatrix W *ᵥ (X j - l2AttentionMean W X i))) •
          (X j - l2AttentionMean W X i) +
      (2 : ℝ) • ∑ j, (l2AttentionProbs W X i j * (H j ⬝ᵥ l2AttentionMatrix W *ᵥ (X i - X j))) •
          (X j - l2AttentionMean W X i)) ᵥ* l2AttentionMatrix W := by
  rw [(hasFDerivAt_l2AttentionHead W X).fderiv, l2AttentionHeadDeriv_apply,
    l2AttentionMeanDeriv_apply]

/-- **The derivative of multi-head L2 self-attention.** Multi-head L2 self-attention is its heads
followed by `multiHeadCombine WV WO`, so its derivative at `X` is the derivatives of the heads
followed by `multiHeadCombine WV WO`. -/
theorem hasFDerivAt_l2MultiHeadAttention [Fintype η] (WQ WV : η → Matrix d k ℝ)
    (WO : Matrix (η × k) e ℝ) (X : n → d → ℝ) :
    HasFDerivAt (l2MultiHeadAttention WQ WV WO)
      ((multiHeadCombine WV WO).comp
        (ContinuousLinearMap.pi fun h ↦ l2AttentionHeadDeriv (WQ h) X)) X := by
  have h : l2MultiHeadAttention (n := n) WQ WV WO =
      multiHeadCombine WV WO ∘ fun X h ↦ l2AttentionHead (WQ h) X := by
    funext X i
    simp [l2MultiHeadAttention_def]
  rw [h]
  exact (multiHeadCombine WV WO).hasFDerivAt.comp X
    (hasFDerivAt_pi.2 fun h ↦ hasFDerivAt_l2AttentionHead (WQ h) X)

/-- Multi-head L2 self-attention is differentiable. -/
theorem differentiable_l2MultiHeadAttention [Fintype η] (WQ WV : η → Matrix d k ℝ)
    (WO : Matrix (η × k) e ℝ) :
    Differentiable ℝ (l2MultiHeadAttention (n := n) WQ WV WO) := fun X ↦
  (hasFDerivAt_l2MultiHeadAttention WQ WV WO X).differentiableAt

/-- **The derivative of multi-head L2 self-attention.** Row `i` of its derivative in the direction
`H` is assembled from the derivatives of the heads as the map itself is assembled from the heads:
it is the concatenation of the rows `(Df^h(X) H)_iᵀ WV h` multiplied by `WO`. -/
theorem fderiv_l2MultiHeadAttention_apply [Fintype η] (WQ WV : η → Matrix d k ℝ)
    (WO : Matrix (η × k) e ℝ) (X H : n → d → ℝ) (i : n) :
    fderiv ℝ (l2MultiHeadAttention WQ WV WO) X H i =
      (fun p : η × k ↦ (fderiv ℝ (l2AttentionHead (WQ p.1)) X H i ᵥ* WV p.1) p.2) ᵥ* WO := by
  simp [(hasFDerivAt_l2MultiHeadAttention WQ WV WO X).fderiv,
    (hasFDerivAt_l2AttentionHead _ X).fderiv]

end Deriv

/-! ### The sup-norm bound on the derivative -/

section Bound

open scoped NNReal

variable (W : Matrix d k ℝ)

/-- `A K A = W (Wᵀ K W) Wᵀ / card k` for `A = l2AttentionMatrix W`. -/
private theorem l2AttentionMatrix_mul_mul (K : Matrix d d ℝ) :
    l2AttentionMatrix W * K * l2AttentionMatrix W =
      ((√(Fintype.card k : ℝ))⁻¹ * (√(Fintype.card k : ℝ))⁻¹) • (W * (Wᵀ * K * W) * Wᵀ) := by
  simp only [l2AttentionMatrix_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]

/-- The largest absolute row sum of `A K A` is at most
`‖W‖∞ ‖Wᵀ K W‖∞ ‖Wᵀ‖∞ / card k`. -/
theorem maxAbsRowSum_l2AttentionMatrix_mul_mul_le (K : Matrix d d ℝ) :
    (maxAbsRowSum (l2AttentionMatrix W * K * l2AttentionMatrix W) : ℝ) ≤
      (√(Fintype.card k : ℝ))⁻¹ * (√(Fintype.card k : ℝ))⁻¹ *
        (maxAbsRowSum W * maxAbsRowSum (Wᵀ * K * W) * maxAbsRowSum Wᵀ) := by
  have h : maxAbsRowSum (W * (Wᵀ * K * W) * Wᵀ) ≤
      maxAbsRowSum W * maxAbsRowSum (Wᵀ * K * W) * maxAbsRowSum Wᵀ :=
    (maxAbsRowSum_mul_le _ _).trans (by gcongr; exact maxAbsRowSum_mul_le _ _)
  rw [l2AttentionMatrix_mul_mul, maxAbsRowSum_smul, NNReal.coe_mul, coe_nnNorm,
    Real.norm_of_nonneg (by positivity)]
  gcongr
  exact_mod_cast h

variable (X : n → d → ℝ) (i : n)

/-- The second moment of the L2 attention weights of row `i`, written in the coordinates
`y_j = x_jᵀ W`: `Σ_j P_ij ‖y_j - y_i‖² ≤ √(card k) c` whenever `card n - 1 ≤ c e^{c + 1}`. -/
private theorem sum_l2AttentionProbs_mul_dotProduct_vecMul_le {c : ℝ}
    (hc : (Fintype.card n : ℝ) - 1 ≤ c * Real.exp (c + 1)) :
    ∑ j, l2AttentionProbs W X i j * ((X j ᵥ* W - X i ᵥ* W) ⬝ᵥ (X j ᵥ* W - X i ᵥ* W)) ≤
      √(Fintype.card k : ℝ) * c := by
  have h := sum_l2AttentionProbs_mul_le W X i hc
  have hq (j : n) : (X j ᵥ* W - X i ᵥ* W) ⬝ᵥ (X j ᵥ* W - X i ᵥ* W) =
      (X i - X j) ᵥ* W ⬝ᵥ (X i - X j) ᵥ* W := by
    rw [← sub_vecMul, ← neg_sub (X i) (X j), neg_vecMul, neg_dotProduct_neg]
  simp only [dotProduct_l2AttentionMatrix_mulVec, mul_div_assoc', ← Finset.sum_div] at h
  simp only [hq]
  rcases (Real.sqrt_nonneg (Fintype.card k : ℝ)).eq_or_lt with h0 | h0
  · have hk : (Fintype.card k : ℝ) = 0 := (Real.sqrt_eq_zero (Nat.cast_nonneg _)).1 h0.symm
    have : IsEmpty k := Fintype.card_eq_zero_iff.1 (by exact_mod_cast hk)
    simp [dotProduct]
  · rwa [div_le_iff₀ h0, mul_comm] at h

/-- Row `i` of the derivative of the head, in the form used for the sup-norm bound: with
`C_i = Σ_j P_ij (x_j - μ_i)(x_j - μ_i)ᵀ`, it is
`(Σ_j P_ij h_j)ᵀ A + 2 h_iᵀ A C_i A + 2 Σ_j P_ij h_jᵀ A (x_i - x_j)(x_j - μ_i)ᵀ A`. -/
private theorem l2AttentionHeadDeriv_apply_eq (H : n → d → ℝ) :
    l2AttentionHeadDeriv W X H i =
      (∑ j, l2AttentionProbs W X i j • H j) ᵥ* l2AttentionMatrix W +
        (2 : ℝ) • (H i ᵥ* (l2AttentionMatrix W *
          (∑ j, l2AttentionProbs W X i j •
            vecMulVec (X j - l2AttentionMean W X i) (X j - l2AttentionMean W X i)) *
          l2AttentionMatrix W)) +
        (2 : ℝ) • ∑ j, l2AttentionProbs W X i j • (H j ᵥ* (l2AttentionMatrix W *
          vecMulVec (X i - X j) (X j - l2AttentionMean W X i) * l2AttentionMatrix W)) := by
  simp only [l2AttentionHeadDeriv_apply, l2AttentionMeanDeriv_apply, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, vecMul_sum, vecMul_smul,
    mul_vecMulVec, vecMulVec_mul, vecMul_vecMulVec, add_vecMul, smul_vecMul, sum_vecMul, smul_smul]

/-- `‖A‖∞ ≤ ‖W‖∞ ‖Wᵀ‖∞ / √(card k)`. -/
theorem maxAbsRowSum_l2AttentionMatrix_le :
    (maxAbsRowSum (l2AttentionMatrix W) : ℝ) ≤
      (√(Fintype.card k : ℝ))⁻¹ * (maxAbsRowSum W * maxAbsRowSum Wᵀ) := by
  rw [l2AttentionMatrix_def, maxAbsRowSum_smul, NNReal.coe_mul, coe_nnNorm,
    Real.norm_of_nonneg (by positivity)]
  gcongr
  exact_mod_cast maxAbsRowSum_mul_le W Wᵀ

/-- The scalar step shared by the covariance and cross terms: if `B ≤ √m (√m c)` with
`m = card k` and `c ≥ 0`, then `(√m)⁻² ‖W‖∞ B ‖Wᵀ‖∞ ≤ c ‖W‖∞ ‖Wᵀ‖∞`. -/
private theorem inv_sqrt_mul_inv_sqrt_mul_le {B c : ℝ} (hc : 0 ≤ c)
    (hB : B ≤ √(Fintype.card k : ℝ) * (√(Fintype.card k : ℝ) * c)) :
    (√(Fintype.card k : ℝ))⁻¹ * (√(Fintype.card k : ℝ))⁻¹ *
        (maxAbsRowSum W * B * maxAbsRowSum Wᵀ) ≤
      c * (maxAbsRowSum W * maxAbsRowSum Wᵀ) := by
  set s := √(Fintype.card k : ℝ)
  have h : (s * s)⁻¹ * B ≤ c := inv_mul_le_of_le_mul₀ (by positivity) hc (by rwa [mul_assoc])
  calc s⁻¹ * s⁻¹ * (maxAbsRowSum W * B * maxAbsRowSum Wᵀ)
      = (s * s)⁻¹ * B * (maxAbsRowSum W * maxAbsRowSum Wᵀ) := by rw [_root_.mul_inv_rev]; ring
    _ ≤ c * (maxAbsRowSum W * maxAbsRowSum Wᵀ) := by gcongr

/-- `(x_j - μ_i)ᵀ W = y_j - Σ_l P_il y_l` for the points `y_l = x_lᵀ W`. -/
private theorem sub_l2AttentionMean_vecMul (j : n) :
    (X j - l2AttentionMean W X i) ᵥ* W =
      X j ᵥ* W - ∑ l, l2AttentionProbs W X i l • (X l ᵥ* W) := by
  simp only [sub_vecMul, l2AttentionMean_def, sum_vecMul, smul_vecMul]

/-- **The covariance term.** With `C_i = Σ_j P_ij (x_j - μ_i)(x_j - μ_i)ᵀ` the covariance of the
tokens under the weights of row `i`, `‖A C_i A‖∞ ≤ c ‖W‖∞ ‖Wᵀ‖∞` whenever
`card n - 1 ≤ c e^{c + 1}` (Kim–Papamakarios–Mnih, Lemma F.3). -/
private theorem maxAbsRowSum_l2AttentionMatrix_mul_covariance_mul_le {c : ℝ}
    (hc : (Fintype.card n : ℝ) - 1 ≤ c * Real.exp (c + 1)) :
    (maxAbsRowSum (l2AttentionMatrix W *
        (∑ j, l2AttentionProbs W X i j •
          vecMulVec (X j - l2AttentionMean W X i) (X j - l2AttentionMean W X i)) *
        l2AttentionMatrix W) : ℝ) ≤
      c * (maxAbsRowSum W * maxAbsRowSum Wᵀ) := by
  have : Nonempty n := ⟨i⟩
  have hWCW : Wᵀ * (∑ j, l2AttentionProbs W X i j •
        vecMulVec (X j - l2AttentionMean W X i) (X j - l2AttentionMean W X i)) * W =
      ∑ j, l2AttentionProbs W X i j •
        vecMulVec (X j ᵥ* W - ∑ l, l2AttentionProbs W X i l • (X l ᵥ* W))
          (X j ᵥ* W - ∑ l, l2AttentionProbs W X i l • (X l ᵥ* W)) := by
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      mul_vecMulVec, vecMulVec_mul, mulVec_transpose, sub_l2AttentionMean_vecMul]
  refine (maxAbsRowSum_l2AttentionMatrix_mul_mul_le W _).trans
    (inv_sqrt_mul_inv_sqrt_mul_le W (nonneg_of_card_sub_one_le_mul_exp hc) ?_)
  rw [hWCW]
  exact (maxAbsRowSum_sum_smul_vecMulVec_sub_sum_smul_le _ (fun j ↦ X j ᵥ* W)
    (fun j ↦ (l2AttentionProbs_pos W X i j).le) (sum_l2AttentionProbs W X i) (X i ᵥ* W)).trans
    (by gcongr; exact sum_l2AttentionProbs_mul_dotProduct_vecMul_le W X i hc)

/-- **The cross term.** `Σ_j P_ij ‖A (x_j - μ_i)(x_i - x_j)ᵀ A‖∞ ≤ c ‖W‖∞ ‖Wᵀ‖∞` whenever
`card n - 1 ≤ c e^{c + 1}` (Kim–Papamakarios–Mnih, Lemma F.4). -/
private theorem sum_mul_maxAbsRowSum_l2AttentionMatrix_mul_vecMulVec_mul_le {c : ℝ}
    (hc : (Fintype.card n : ℝ) - 1 ≤ c * Real.exp (c + 1)) :
    ∑ j, l2AttentionProbs W X i j * (maxAbsRowSum (l2AttentionMatrix W *
        vecMulVec (X j - l2AttentionMean W X i) (X i - X j) * l2AttentionMatrix W) : ℝ) ≤
      c * (maxAbsRowSum W * maxAbsRowSum Wᵀ) := by
  have : Nonempty n := ⟨i⟩
  have hWKW (j : n) : Wᵀ * vecMulVec (X j - l2AttentionMean W X i) (X i - X j) * W =
      vecMulVec (X j ᵥ* W - ∑ l, l2AttentionProbs W X i l • (X l ᵥ* W)) (X i ᵥ* W - X j ᵥ* W) := by
    rw [mul_vecMulVec, vecMulVec_mul, mulVec_transpose, sub_l2AttentionMean_vecMul, sub_vecMul]
  calc ∑ j, l2AttentionProbs W X i j * (maxAbsRowSum (l2AttentionMatrix W *
          vecMulVec (X j - l2AttentionMean W X i) (X i - X j) * l2AttentionMatrix W) : ℝ)
      ≤ ∑ j, l2AttentionProbs W X i j * ((√(Fintype.card k : ℝ))⁻¹ * (√(Fintype.card k : ℝ))⁻¹ *
          (maxAbsRowSum W * maxAbsRowSum (vecMulVec
            (X j ᵥ* W - ∑ l, l2AttentionProbs W X i l • (X l ᵥ* W)) (X i ᵥ* W - X j ᵥ* W)) *
              maxAbsRowSum Wᵀ)) := by
        gcongr with j
        · exact (l2AttentionProbs_pos W X i j).le
        · rw [← hWKW]
          exact maxAbsRowSum_l2AttentionMatrix_mul_mul_le W _
    _ = (√(Fintype.card k : ℝ))⁻¹ * (√(Fintype.card k : ℝ))⁻¹ *
          (maxAbsRowSum W * (∑ j, l2AttentionProbs W X i j * (maxAbsRowSum (vecMulVec
            (X j ᵥ* W - ∑ l, l2AttentionProbs W X i l • (X l ᵥ* W)) (X i ᵥ* W - X j ᵥ* W)) : ℝ)) *
              maxAbsRowSum Wᵀ) := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ c * (maxAbsRowSum W * maxAbsRowSum Wᵀ) := by
        refine inv_sqrt_mul_inv_sqrt_mul_le W (nonneg_of_card_sub_one_le_mul_exp hc) ?_
        exact (sum_mul_maxAbsRowSum_vecMulVec_sub_sum_smul_le _ (fun j ↦ X j ᵥ* W)
          (fun j ↦ (l2AttentionProbs_pos W X i j).le) (sum_l2AttentionProbs W X i)
            (X i ᵥ* W)).trans
          (by gcongr; exact sum_l2AttentionProbs_mul_dotProduct_vecMul_le W X i hc)

/-- The first term of the derivative of the head: `‖(Σ_j P_ij h_j)ᵀ A‖ ≤ ‖A‖∞ ‖H‖`, with
`‖A‖∞ ≤ ‖W‖∞ ‖Wᵀ‖∞ / √(card k)`. -/
private theorem norm_sum_l2AttentionProbs_smul_vecMul_le (H : n → d → ℝ) :
    ‖(∑ j, l2AttentionProbs W X i j • H j) ᵥ* l2AttentionMatrix W‖ ≤
      (√(Fintype.card k : ℝ))⁻¹ * (maxAbsRowSum W * maxAbsRowSum Wᵀ) * ‖H‖ := by
  refine (norm_vecMul_le _ _).trans ?_
  rw [transpose_l2AttentionMatrix]
  gcongr
  · exact maxAbsRowSum_l2AttentionMatrix_le W
  · exact norm_sum_smul_le (fun j _ ↦ (l2AttentionProbs_pos W X i j).le)
      (sum_l2AttentionProbs W X i) fun j _ ↦ norm_le_pi_norm H j

/-- The covariance term of the derivative of the head:
`‖h_iᵀ A C_i A‖ ≤ c ‖W‖∞ ‖Wᵀ‖∞ ‖H‖` whenever `card n - 1 ≤ c e^{c + 1}`. -/
private theorem norm_vecMul_l2AttentionMatrix_mul_covariance_mul_le {c : ℝ}
    (hc : (Fintype.card n : ℝ) - 1 ≤ c * Real.exp (c + 1)) (H : n → d → ℝ) :
    ‖H i ᵥ* (l2AttentionMatrix W *
        (∑ j, l2AttentionProbs W X i j •
          vecMulVec (X j - l2AttentionMean W X i) (X j - l2AttentionMean W X i)) *
        l2AttentionMatrix W)‖ ≤ c * (maxAbsRowSum W * maxAbsRowSum Wᵀ) * ‖H‖ := by
  have : Nonempty n := ⟨i⟩
  refine (norm_vecMul_le _ _).trans ?_
  simp only [transpose_mul, transpose_l2AttentionMatrix, ← Matrix.mul_assoc, transpose_sum,
    transpose_smul, transpose_vecMulVec]
  exact mul_le_mul (maxAbsRowSum_l2AttentionMatrix_mul_covariance_mul_le W X i hc)
    (norm_le_pi_norm H i) (norm_nonneg _)
    (mul_nonneg (nonneg_of_card_sub_one_le_mul_exp hc) (by positivity))

/-- The cross term of the derivative of the head:
`‖Σ_j P_ij h_jᵀ A (x_i - x_j)(x_j - μ_i)ᵀ A‖ ≤ c ‖W‖∞ ‖Wᵀ‖∞ ‖H‖` whenever
`card n - 1 ≤ c e^{c + 1}`. -/
private theorem norm_sum_l2AttentionProbs_smul_vecMul_vecMulVec_le {c : ℝ}
    (hc : (Fintype.card n : ℝ) - 1 ≤ c * Real.exp (c + 1)) (H : n → d → ℝ) :
    ‖∑ j, l2AttentionProbs W X i j • (H j ᵥ* (l2AttentionMatrix W *
        vecMulVec (X i - X j) (X j - l2AttentionMean W X i) * l2AttentionMatrix W))‖ ≤
      c * (maxAbsRowSum W * maxAbsRowSum Wᵀ) * ‖H‖ := by
  calc _ ≤ ∑ j, l2AttentionProbs W X i j * ((maxAbsRowSum (l2AttentionMatrix W *
        vecMulVec (X j - l2AttentionMean W X i) (X i - X j) * l2AttentionMatrix W) : ℝ) *
          ‖H‖) := by
        refine norm_sum_le_of_le _ fun j _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (l2AttentionProbs_pos W X i j).le]
        refine mul_le_mul_of_nonneg_left ((norm_vecMul_le _ _).trans ?_)
          (l2AttentionProbs_pos W X i j).le
        simp only [transpose_mul, transpose_l2AttentionMatrix, transpose_vecMulVec,
          ← Matrix.mul_assoc]
        gcongr
        exact norm_le_pi_norm H j
    _ = (∑ j, l2AttentionProbs W X i j * (maxAbsRowSum (l2AttentionMatrix W *
        vecMulVec (X j - l2AttentionMean W X i) (X i - X j) * l2AttentionMatrix W) : ℝ)) *
          ‖H‖ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ c * (maxAbsRowSum W * maxAbsRowSum Wᵀ) * ‖H‖ := by
        gcongr
        exact sum_mul_maxAbsRowSum_l2AttentionMatrix_mul_vecMulVec_mul_le W X i hc

/-- Row `i` of the derivative of the head has sup norm at most
`(4c + 1/√(card k)) ‖W‖∞ ‖Wᵀ‖∞ ‖H‖` whenever `card n - 1 ≤ c e^{c + 1}`. -/
private theorem norm_l2AttentionHeadDeriv_apply_le {c : ℝ}
    (hc : (Fintype.card n : ℝ) - 1 ≤ c * Real.exp (c + 1)) (H : n → d → ℝ) :
    ‖l2AttentionHeadDeriv W X H i‖ ≤
      (4 * c + (√(Fintype.card k : ℝ))⁻¹) * (maxAbsRowSum W * maxAbsRowSum Wᵀ) * ‖H‖ := by
  have h₁ := norm_sum_l2AttentionProbs_smul_vecMul_le W X i H
  have h₂ := norm_vecMul_l2AttentionMatrix_mul_covariance_mul_le W X i hc H
  have h₃ := norm_sum_l2AttentionProbs_smul_vecMul_vecMulVec_le W X i hc H
  rw [l2AttentionHeadDeriv_apply_eq]
  refine norm_add₃_le.trans ?_
  rw [norm_smul, norm_smul, Real.norm_two]
  linarith

/-- **The sup-norm bound on the derivative of the head** (Kim–Papamakarios–Mnih, inequality (33)).
Whenever `card n - 1 ≤ c e^{c + 1}`, the derivative of the head of L2 self-attention has operator
norm at most the nonnegative part of `(4c + 1/√(card k)) ‖W‖∞ ‖Wᵀ‖∞` for the sup norm, where
`‖·‖∞` is the largest absolute row sum. For `card n ≥ 1` the hypothesis forces `c ≥ 0`, so this
is the bound `(4c + 1/√(card k)) ‖W‖∞ ‖Wᵀ‖∞` itself; for `card n = 0` the derivative is zero. -/
theorem nnNorm_l2AttentionHeadDeriv_le {c : ℝ}
    (hc : (Fintype.card n : ℝ) - 1 ≤ c * Real.exp (c + 1)) :
    ‖l2AttentionHeadDeriv W X‖₊ ≤
      Real.toNNReal ((4 * c + (√(Fintype.card k : ℝ))⁻¹) * (maxAbsRowSum W * maxAbsRowSum Wᵀ)) := by
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun H ↦
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
      (norm_l2AttentionHeadDeriv_apply_le W X i hc H).trans ?_
  gcongr
  exact Real.le_coe_toNNReal _

end Bound

section MultiHead

open scoped NNReal

variable [Fintype η] [Fintype e]

/-- Assembling the heads costs at most `‖W_Oᵀ‖∞ max_h ‖(W_V^h)ᵀ‖∞` in the sup norm. -/
theorem nnNorm_multiHeadCombine_le (WV : η → Matrix d k ℝ) (WO : Matrix (η × k) e ℝ) :
    ‖multiHeadCombine (n := n) WV WO‖₊ ≤
      maxAbsRowSum WOᵀ * Finset.univ.sup fun h ↦ maxAbsRowSum (WV h)ᵀ := by
  refine ContinuousLinearMap.opNNNorm_le_bound _ _ fun Y ↦ pi_nnNorm_le_iff.2 fun i ↦ ?_
  rw [multiHeadCombine_apply, mul_assoc]
  refine (nnNorm_vecMul_le _ _).trans
    (mul_le_mul_of_nonneg_left (pi_nnNorm_le_iff.2 fun p ↦ ?_) zero_le)
  calc ‖(Y p.1 i ᵥ* WV p.1) p.2‖₊ ≤ ‖Y p.1 i ᵥ* WV p.1‖₊ := nnNorm_le_pi_nnNorm _ _
    _ ≤ maxAbsRowSum (WV p.1)ᵀ * ‖Y p.1 i‖₊ := nnNorm_vecMul_le _ _
    _ ≤ (Finset.univ.sup fun h ↦ maxAbsRowSum (WV h)ᵀ) * ‖Y‖₊ := by
        gcongr
        · exact Finset.le_sup (f := fun h ↦ maxAbsRowSum (WV h)ᵀ) (Finset.mem_univ p.1)
        · exact (nnNorm_le_pi_nnNorm _ i).trans (nnNorm_le_pi_nnNorm Y p.1)

/-- **The sup-norm bound on the derivative of multi-head L2 self-attention.** Whenever
`card n - 1 ≤ c e^{c + 1}`, the derivative of multi-head L2 self-attention has operator norm at
most the nonnegative part of
`(4c + 1/√(card k)) ‖W_Oᵀ‖∞ max_h ‖W_Q^h‖∞ ‖(W_Q^h)ᵀ‖∞ max_h ‖(W_V^h)ᵀ‖∞` for the sup norm,
where `‖·‖∞` is the largest absolute row sum. For `card n ≥ 1` the hypothesis forces `c ≥ 0`, so
this is the displayed bound itself; for `card n = 0` the derivative is zero. -/
theorem nnNorm_fderiv_l2MultiHeadAttention_le {c : ℝ}
    (hc : (Fintype.card n : ℝ) - 1 ≤ c * Real.exp (c + 1)) (WQ WV : η → Matrix d k ℝ)
    (WO : Matrix (η × k) e ℝ) (X : n → d → ℝ) :
    ‖fderiv ℝ (l2MultiHeadAttention WQ WV WO) X‖₊ ≤
      Real.toNNReal ((4 * c + (√(Fintype.card k : ℝ))⁻¹) * maxAbsRowSum WOᵀ *
        (Finset.univ.sup fun h ↦ maxAbsRowSum (WQ h) * maxAbsRowSum (WQ h)ᵀ) *
          Finset.univ.sup fun h ↦ maxAbsRowSum (WV h)ᵀ) := by
  have hmul (r : ℝ) (p : ℝ≥0) : Real.toNNReal (r * p) = Real.toNNReal r * p := by
    rw [mul_comm, Real.toNNReal_mul p.coe_nonneg, Real.toNNReal_coe, mul_comm]
  -- Each head contributes at most the nonnegative part of `4c + 1/√(card k)` times
  -- `max_h ‖W_Q^h‖∞ ‖(W_Q^h)ᵀ‖∞`.
  have hheads : ‖ContinuousLinearMap.pi fun h ↦ l2AttentionHeadDeriv (WQ h) X‖ ≤
      (Real.toNNReal (4 * c + (√(Fintype.card k : ℝ))⁻¹) *
        Finset.univ.sup fun h ↦ maxAbsRowSum (WQ h) * maxAbsRowSum (WQ h)ᵀ : ℝ≥0) := by
    refine ContinuousLinearMap.norm_pi_le_of_le (fun h ↦ ?_) (NNReal.coe_nonneg _)
    rw [← coe_nnNorm, NNReal.coe_le_coe]
    refine (nnNorm_l2AttentionHeadDeriv_le (WQ h) X hc).trans ?_
    rw [← NNReal.coe_mul, hmul]
    gcongr
    exact Finset.le_sup (f := fun h ↦ maxAbsRowSum (WQ h) * maxAbsRowSum (WQ h)ᵀ)
      (Finset.mem_univ h)
  rw [(hasFDerivAt_l2MultiHeadAttention WQ WV WO X).fderiv, hmul, hmul, hmul]
  refine (ContinuousLinearMap.opNNNorm_comp_le _ _).trans ?_
  calc _ ≤ maxAbsRowSum WOᵀ * (Finset.univ.sup fun h ↦ maxAbsRowSum (WV h)ᵀ) *
        (Real.toNNReal (4 * c + (√(Fintype.card k : ℝ))⁻¹) *
          Finset.univ.sup fun h ↦ maxAbsRowSum (WQ h) * maxAbsRowSum (WQ h)ᵀ) :=
      mul_le_mul' (nnNorm_multiHeadCombine_le WV WO) (by exact_mod_cast hheads)
    _ = _ := by ring

/-- **L2 multi-head self-attention is Lipschitz for the sup norm** (Kim–Papamakarios–Mnih,
Theorem 3.2). Whenever `card n - 1 ≤ c e^{c + 1}`, multi-head L2 self-attention is Lipschitz with
constant the nonnegative part (`Real.toNNReal`) of
`(4c + 1/√(card k)) ‖W_Oᵀ‖∞ max_h ‖W_Q^h‖∞ ‖(W_Q^h)ᵀ‖∞ max_h ‖(W_V^h)ᵀ‖∞`, where
`‖·‖∞` is the largest absolute row sum. For `card n ≥ 1` the hypothesis says that `c` is at least
the solution of `c e^{c + 1} = card n - 1`, which is at most `log (card n)`; it forces `c ≥ 0`, so
the constant is nonnegative and `Real.toNNReal` only matters when there are no tokens. -/
theorem lipschitzWith_l2MultiHeadAttention {c : ℝ}
    (hc : (Fintype.card n : ℝ) - 1 ≤ c * Real.exp (c + 1)) (WQ WV : η → Matrix d k ℝ)
    (WO : Matrix (η × k) e ℝ) :
    LipschitzWith (Real.toNNReal ((4 * c + (√(Fintype.card k : ℝ))⁻¹) * maxAbsRowSum WOᵀ *
        (Finset.univ.sup fun h ↦ maxAbsRowSum (WQ h) * maxAbsRowSum (WQ h)ᵀ) *
          Finset.univ.sup fun h ↦ maxAbsRowSum (WV h)ᵀ))
      (l2MultiHeadAttention (n := n) WQ WV WO) :=
  lipschitzWith_of_nnNorm_fderiv_le (differentiable_l2MultiHeadAttention WQ WV WO)
    fun X ↦ nnNorm_fderiv_l2MultiHeadAttention_le hc WQ WV WO X

variable (WQ WV : η → Matrix d k ℝ) (WO : Matrix (η × k) e ℝ)

/-- The sup-norm Lipschitz bound for tied L2 multi-head attention as a function of token count,
using the sharp Gaussian bound. -/
def l2MultiHeadAttentionBound (N : ℕ) : ℝ≥0 :=
  Real.toNNReal ((4 * gaussianWeightBound N + (√(Fintype.card k : ℝ))⁻¹) * maxAbsRowSum WOᵀ *
    (Finset.univ.sup fun h ↦ maxAbsRowSum (WQ h) * maxAbsRowSum (WQ h)ᵀ) *
      Finset.univ.sup fun h ↦ maxAbsRowSum (WV h)ᵀ)

/-- The Lipschitz bound in terms of the Gaussian bound and the matrix row sums. -/
theorem l2MultiHeadAttentionBound_def (N : ℕ) :
    l2MultiHeadAttentionBound WQ WV WO N =
      Real.toNNReal ((4 * gaussianWeightBound N + (√(Fintype.card k : ℝ))⁻¹) * maxAbsRowSum WOᵀ *
        (Finset.univ.sup fun h ↦ maxAbsRowSum (WQ h) * maxAbsRowSum (WQ h)ᵀ) *
          Finset.univ.sup fun h ↦ maxAbsRowSum (WV h)ᵀ) := by
  rw [l2MultiHeadAttentionBound.eq_def]

/-- The real value of the Lipschitz bound separates the token and weight factors. -/
@[simp]
theorem coe_l2MultiHeadAttentionBound (N : ℕ) :
    (l2MultiHeadAttentionBound WQ WV WO N : ℝ) =
      (4 * gaussianWeightBound N + (√(Fintype.card k : ℝ))⁻¹) *
        ↑(maxAbsRowSum WOᵀ * (Finset.univ.sup fun h ↦ maxAbsRowSum (WQ h) * maxAbsRowSum (WQ h)ᵀ) *
          Finset.univ.sup fun h ↦ maxAbsRowSum (WV h)ᵀ) := by
  have := gaussianWeightBound_nonneg N
  rw [l2MultiHeadAttentionBound_def, Real.coe_toNNReal _ (by positivity)]
  simp only [NNReal.coe_mul, mul_assoc]

/-- The L2 multi-head bound with the Gaussian parameter chosen from the token count. -/
theorem lipschitzWith_l2MultiHeadAttention_bound :
    LipschitzWith (l2MultiHeadAttentionBound WQ WV WO (Fintype.card n))
      (l2MultiHeadAttention (n := n) WQ WV WO) := by
  rw [l2MultiHeadAttentionBound_def]
  apply lipschitzWith_l2MultiHeadAttention
  rw [gaussianWeightBound_mul_exp]
  cases isEmpty_or_nonempty n with
  | inl => simp
  | inr => rw [Nat.cast_pred Fintype.card_pos]

open Filter Real
open scoped Topology

/-- For fixed weights with row-sum factor `A` and head width `m`, the Lipschitz bound is
`4 A (log N - log (log N)) + (1/√m - 4) A + o(1)`, even if `A = 0`. -/
theorem tendsto_l2MultiHeadAttentionBound_sub :
    let A : ℝ≥0 := maxAbsRowSum WOᵀ *
      (Finset.univ.sup fun h ↦ maxAbsRowSum (WQ h) * maxAbsRowSum (WQ h)ᵀ) *
        Finset.univ.sup fun h ↦ maxAbsRowSum (WV h)ᵀ
    Tendsto (fun N : ℕ ↦ (l2MultiHeadAttentionBound WQ WV WO N : ℝ) -
      4 * (log N - log (log N)) * A) atTop (𝓝 (((√(Fintype.card k : ℝ))⁻¹ - 4) * A)) := by
  intro A
  have h := (((tendsto_gaussianWeightBound_sub_log_sub_log_log.const_mul 4).const_add
    (√(Fintype.card k : ℝ))⁻¹).mul_const (A : ℝ))
  rw [mul_neg_one, ← sub_eq_add_neg] at h
  refine h.congr fun N ↦ ?_
  rw [coe_l2MultiHeadAttentionBound]
  dsimp [A]
  ring

end MultiHead

end TauCeti
