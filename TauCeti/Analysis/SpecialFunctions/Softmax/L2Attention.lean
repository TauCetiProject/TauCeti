/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Softmax.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Calculus.FDeriv.Matrix
import TauCeti.Analysis.SpecialFunctions.Softmax.GaussianWeights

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
sets up the maps and computes two of the ingredients of that bound: the derivative of the head in
covariance form, and the second moment of the weights, which the Gaussian-weight bound
`TauCeti.sum_exp_neg_div_mul_le` controls. The sup-norm estimates of the covariance and cross
terms of the derivative and the resulting operator-norm bound are not proved here.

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

## References

* H. Kim, G. Papamakarios and A. Mnih, *The Lipschitz constant of self-attention*, ICML 2021,
  arXiv:2006.04710, Section 3.2 (the definition of L2 multi-head self-attention) and Appendix F
  (equations (25) and (26) for the derivative of the head, and Lemmas F.2 and F.3 for the second
  moment of the weights).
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
  unfold l2AttentionMeanDeriv
  rfl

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
  unfold l2AttentionHeadDeriv
  rfl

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
  unfold multiHeadCombine
  rfl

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

/-- In the `h_i` part of the derivative, the centre `c` of the scores can be replaced by the
mean `μ`: `Σ_j p_j (uᵀ A (x_j - c)) (x_j - μ) = Σ_j p_j (uᵀ A (x_j - μ)) (x_j - μ)`. -/
private theorem sum_mul_dotProduct_mulVec_sub_smul {p : n → ℝ} (hp : ∑ j, p j = 1)
    (x : n → d → ℝ) (A : Matrix d d ℝ) (u c : d → ℝ) :
    ∑ j, (p j * (u ⬝ᵥ A *ᵥ (x j - c))) • (x j - ∑ l, p l • x l) =
      ∑ j, (p j * (u ⬝ᵥ A *ᵥ (x j - ∑ l, p l • x l))) • (x j - ∑ l, p l • x l) := by
  have h : ∀ j, (p j * (u ⬝ᵥ A *ᵥ (x j - c))) • (x j - ∑ l, p l • x l) =
      (p j * (u ⬝ᵥ A *ᵥ (x j - ∑ l, p l • x l))) • (x j - ∑ l, p l • x l) +
        (u ⬝ᵥ A *ᵥ (∑ l, p l • x l - c)) • (p j • (x j - ∑ l, p l • x l)) := fun j ↦ by
    rw [smul_smul, ← add_smul]
    congr 1
    simp only [mulVec_sub, dotProduct_sub]
    ring
  simp only [h, Finset.sum_add_distrib, ← Finset.smul_sum, sum_smul_sub_sum_smul hp, smul_zero,
    add_zero]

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
  refine (hf ▸ h).congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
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
  have hcentre := sum_mul_dotProduct_mulVec_sub_smul (sum_l2AttentionProbs W X i) X
    (l2AttentionMatrix W) (H i) (X i)
  rw [← l2AttentionMean_def] at hcentre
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

end TauCeti
