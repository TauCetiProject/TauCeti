/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Softmax.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Symmetric
import TauCeti.Data.Matrix.Mul

/-!
# Scaled dot-product attention and its derivative

Scaled dot-product attention takes queries `Q : n → d → ℝ`, keys `K : m → d → ℝ` and values
`V : m → e → ℝ` (row `i` of each being one token) and returns the rows
`attention Q K V i = Σ_j P_ij V_j`, where the weights `P_i· = softmax (S_i·)` are the softmax of
the scores `S_ij = Q_i ⬝ᵥ K_j / √(card d)`. In matrix form this is `softmax_row (Q Kᵀ / √d) V`.

This file computes the derivative of `(Q, K, V) ↦ attention Q K V`. In the direction
`(dQ, dK, dV)`, with `dS = dQ Kᵀ / √d + Q dKᵀ / √d` the derivative of the scores, it is

  `P dV + (P ⊙ (dS - rowsum (P ⊙ dS) 1ᵀ)) V`,

the second term being the softmax Jacobian `diag p - p pᵀ` applied row by row
(`TauCeti.hasFDerivAt_softmax`). It also gives the backward maps used to train attention layers
and proves that they are the transpose of the derivative: for every output cotangent `dO`,
pairing the derivative with `dO` gives `Σ dQ ⊙ ∂Q + Σ dK ⊙ ∂K + Σ dV ⊙ ∂V`, with
`∂V = Pᵀ dO`, `∂Q = G K / √d`, `∂K = Gᵀ Q / √d` and `G = P ⊙ (dO Vᵀ - rowsum (P ⊙ dO Vᵀ) 1ᵀ)`.

Through the chain rule this gives the derivative of dot-product self-attention
`X ↦ attention (X W_Q) (X W_K) (X W_V)`, whose queries, keys and values are the tokens `X` times
weight matrices. With at least two tokens, `W_Q W_Kᵀ ≠ 0` and `W_V ≠ 0`, this derivative is
unbounded, so self-attention is not Lipschitz. The witnesses are the token matrices `X_r` whose
only nonzero row is `r u` for a suitable `u`: a query with zero row has uniform weights, and in
a fixed direction one entry of the derivative at `X_r` grows like `r²`.

Data matrices are functions of two finite index types with the row index first, as for the
tokens of a sequence. When `d` is empty the scores are `0` whatever the value of `√0`, and the
weights are uniform.

## Main definitions

* `TauCeti.attentionScores`: the scores `S_ij = Q_i ⬝ᵥ K_j / √(card d)`.
* `TauCeti.attentionProbs`: the weights `P_i· = softmax (S_i·)`.
* `TauCeti.attention`: scaled dot-product attention, row `i` being `Σ_j P_ij V_j`.
* `TauCeti.attentionDeriv`: its derivative in the direction `(dQ, dK, dV)`, bundled as a
  continuous linear map in `TauCeti.attentionDerivCLM`.
* `TauCeti.attentionBackScores`, `TauCeti.attentionBackQ`, `TauCeti.attentionBackK`,
  `TauCeti.attentionBackV`: the backward maps.

## Main results

* `TauCeti.attentionScores_vecMul`, `TauCeti.attentionScores_vecMul_sqrt_smul`: the scores of
  queries and keys obtained by right multiplication by matrices are the values of a bilinear form.
* `TauCeti.hasFDerivAt_attention`: attention has derivative `TauCeti.attentionDerivCLM` at every
  `(Q, K, V)`; `TauCeti.differentiable_attention` and `TauCeti.fderiv_attention_apply` follow.
* `TauCeti.attentionDeriv_eq_sum_smul_sub_attention`: the derivative of attention with the values
  centred at the output row.
* `TauCeti.sum_attentionDeriv_dotProduct`: the backward maps are the transpose of the derivative.
* `TauCeti.not_bddAbove_range_norm_fderiv_attention_vecMul`: with at least two tokens,
  `W_Q W_Kᵀ ≠ 0` and `W_V ≠ 0`, the derivative of dot-product self-attention is unbounded, and
  `TauCeti.not_lipschitzWith_attention_vecMul`: under the same hypotheses, dot-product
  self-attention is not `K`-Lipschitz for the sup norm, whatever `K`.

## References

* A. Vaswani, N. Shazeer, N. Parmar, J. Uszkoreit, L. Jones, A. N. Gomez, Ł. Kaiser and
  I. Polosukhin, *Attention is all you need*, NeurIPS 2017, arXiv:1706.03762, §3.2.1,
  equation (1).
* H. Kim, G. Papamakarios and A. Mnih, *The Lipschitz constant of self-attention*, ICML 2021,
  arXiv:2006.04710, Theorem 3.1 and Appendix C: the unbounded-Jacobian argument showing that
  dot-product self-attention is not Lipschitz.
* The backward maps of attention with `n × d` queries, keys and values are also proved correct
  in the Lean 4 project *Verified Deep Learning with Lean 4* (brettkoonce/lean4-mlir, file
  `LeanMlir/Proofs/Architectures/Attention.lean`, `sdpaBackQ_correct`, `sdpaBackK_correct`,
  `sdpaBackV_correct`), on its own vector type.
-/

public section

noncomputable section

namespace TauCeti

open Matrix

variable {n m d e : Type*}

/-! ### Definitions -/

section Defs

variable [Fintype m] [Fintype d]

/-- The scores of scaled dot-product attention: `S_ij = Q_i ⬝ᵥ K_j / √(card d)` for queries
`Q` and keys `K` of dimension `d`. -/
def attentionScores (Q : n → d → ℝ) (K : m → d → ℝ) (i : n) (j : m) : ℝ :=
  Q i ⬝ᵥ K j / √(Fintype.card d : ℝ)

/-- The weights of scaled dot-product attention: row `i` is the softmax of the scores of
query `i`. -/
def attentionProbs (Q : n → d → ℝ) (K : m → d → ℝ) (i : n) : m → ℝ :=
  softmax (attentionScores Q K i)

/-- Scaled dot-product attention `softmax_row (Q Kᵀ / √d) V`: row `i` is `Σ_j P_ij V_j`. -/
def attention (Q : n → d → ℝ) (K : m → d → ℝ) (V : m → e → ℝ) (i : n) : e → ℝ :=
  ∑ j, attentionProbs Q K i j • V j

/-- The derivative of attention at `(Q, K, V)` in the direction `(dQ, dK, dV)`: row `i` is
`Σ_j P_ij dV_j + Σ_j P_ij (dS_ij - Σ_l P_il dS_il) V_j`, where
`dS = attentionScores dQ K + attentionScores Q dK` is the derivative of the scores. -/
def attentionDeriv (Q : n → d → ℝ) (K : m → d → ℝ) (V : m → e → ℝ) (dQ : n → d → ℝ)
    (dK : m → d → ℝ) (dV : m → e → ℝ) (i : n) : e → ℝ :=
  ∑ j, attentionProbs Q K i j • dV j +
    ∑ j, (attentionProbs Q K i j *
      (attentionScores dQ K i j + attentionScores Q dK i j -
        ∑ l, attentionProbs Q K i l * (attentionScores dQ K i l + attentionScores Q dK i l))) •
      V j

/-- The backward map of attention to the scores, for an output cotangent `dO`:
`G = P ⊙ (dO Vᵀ - rowsum (P ⊙ dO Vᵀ) 1ᵀ)`, that is
`G_ij = P_ij (dO_i ⬝ᵥ V_j - Σ_l P_il (dO_i ⬝ᵥ V_l))`. -/
def attentionBackScores [Fintype e] (Q : n → d → ℝ) (K : m → d → ℝ) (V : m → e → ℝ)
    (dO : n → e → ℝ) (i : n) (j : m) : ℝ :=
  attentionProbs Q K i j * (dO i ⬝ᵥ V j - ∑ l, attentionProbs Q K i l * (dO i ⬝ᵥ V l))

/-- The backward map of attention to the queries: `G K / √(card d)`, row `i` being
`(√(card d))⁻¹ Σ_j G_ij K_j`. -/
def attentionBackQ [Fintype e] (Q : n → d → ℝ) (K : m → d → ℝ) (V : m → e → ℝ)
    (dO : n → e → ℝ) (i : n) : d → ℝ :=
  (√(Fintype.card d : ℝ))⁻¹ • ∑ j, attentionBackScores Q K V dO i j • K j

/-- The backward map of attention to the keys: `Gᵀ Q / √(card d)`, row `j` being
`(√(card d))⁻¹ Σ_i G_ij Q_i`. -/
def attentionBackK [Fintype n] [Fintype e] (Q : n → d → ℝ) (K : m → d → ℝ) (V : m → e → ℝ)
    (dO : n → e → ℝ) (j : m) : d → ℝ :=
  (√(Fintype.card d : ℝ))⁻¹ • ∑ i, attentionBackScores Q K V dO i j • Q i

/-- The backward map of attention to the values: `Pᵀ dO`, row `j` being `Σ_i P_ij dO_i`. -/
def attentionBackV [Fintype n] (Q : n → d → ℝ) (K : m → d → ℝ) (dO : n → e → ℝ) (j : m) :
    e → ℝ :=
  ∑ i, attentionProbs Q K i j • dO i

end Defs

/-! ### Basic API -/

section Basic

variable [Fintype m] [Fintype d] (Q : n → d → ℝ) (K : m → d → ℝ) (V : m → e → ℝ) (i : n)

omit [Fintype m] in
/-- The scores are `S_ij = Q_i ⬝ᵥ K_j / √(card d)`. -/
theorem attentionScores_apply (j : m) :
    attentionScores Q K i j = Q i ⬝ᵥ K j / √(Fintype.card d : ℝ) := by
  rw [attentionScores.eq_def]

omit [Fintype m] in
/-- Scaled dot-product attention scores with queries `y_iᵀ (√(card d) A)` and keys `z_j` are the
scores `y_iᵀ A z_j` of the bilinear form `A`. When `d` is empty both sides are `0`. -/
theorem attentionScores_vecMul_sqrt_smul (A : Matrix d d ℝ) (Y : n → d → ℝ) (Z : m → d → ℝ)
    (i : n) (j : m) :
    attentionScores (fun i ↦ Y i ᵥ* (√(Fintype.card d : ℝ) • A)) Z i j = Y i ⬝ᵥ A *ᵥ Z j := by
  rcases isEmpty_or_nonempty d with hd | hd
  · simp [attentionScores_apply, dotProduct]
  have : √(Fintype.card d : ℝ) ≠ 0 := by positivity
  simp only [attentionScores_apply, vecMul_smul, smul_dotProduct, smul_eq_mul,
    ← dotProduct_mulVec]
  field_simp

omit [Fintype m] in
/-- Scaled dot-product attention scores with queries `y_iᵀ W_Q` and keys `z_jᵀ W_K` are the scores
`y_iᵀ A z_j` of the bilinear form `A = (√(card k))⁻¹ W_Q W_Kᵀ`. -/
theorem attentionScores_vecMul {k : Type*} [Fintype k] (WQ WK : Matrix d k ℝ) (Y : n → d → ℝ)
    (Z : m → d → ℝ) (i : n) (j : m) :
    attentionScores (fun i ↦ Y i ᵥ* WQ) (fun j ↦ Z j ᵥ* WK) i j =
      Y i ⬝ᵥ ((√(Fintype.card k : ℝ))⁻¹ • (WQ * WKᵀ)) *ᵥ Z j := by
  simp only [attentionScores_apply, smul_mulVec, dotProduct_smul, ← mulVec_mulVec,
    mulVec_transpose, dotProduct_mulVec, smul_eq_mul]
  ring

/-- The weights of row `i` are the softmax of the scores of query `i`. -/
theorem attentionProbs_def : attentionProbs Q K i = softmax (attentionScores Q K i) := by
  rw [attentionProbs.eq_def]

/-- Every attention weight is positive. -/
theorem attentionProbs_pos (j : m) : 0 < attentionProbs Q K i j := by
  rw [attentionProbs_def]
  exact softmax_pos _ j

/-- The attention weights of each row sum to one. -/
@[simp]
theorem sum_attentionProbs [Nonempty m] : ∑ j, attentionProbs Q K i j = 1 := by
  rw [attentionProbs_def, sum_softmax]

/-- Row `i` of attention is `Σ_j P_ij V_j`. -/
theorem attention_def : attention Q K V i = ∑ j, attentionProbs Q K i j • V j := by
  rw [attention.eq_def]

/-- The entries of attention: `attention Q K V i c = Σ_j P_ij V_jc`. -/
theorem attention_apply (c : e) :
    attention Q K V i c = ∑ j, attentionProbs Q K i j * V j c := by
  simp [attention_def, Finset.sum_apply]

/-- Row `i` of the derivative of attention is
`Σ_j P_ij dV_j + Σ_j P_ij (dS_ij - Σ_l P_il dS_il) V_j`. -/
theorem attentionDeriv_def (dQ : n → d → ℝ) (dK : m → d → ℝ) (dV : m → e → ℝ) :
    attentionDeriv Q K V dQ dK dV i = ∑ j, attentionProbs Q K i j • dV j +
      ∑ j, (attentionProbs Q K i j *
        (attentionScores dQ K i j + attentionScores Q dK i j -
          ∑ l, attentionProbs Q K i l * (attentionScores dQ K i l + attentionScores Q dK i l))) •
        V j := by
  rw [attentionDeriv.eq_def]

/-- Row `i` of the derivative of attention in centred form:
`Σ_j P_ij dV_j + Σ_j P_ij dS_ij (V_j - attention Q K V i)`, the values being centred at row `i`
of attention. -/
theorem attentionDeriv_eq_sum_smul_sub_attention (dQ : n → d → ℝ) (dK : m → d → ℝ)
    (dV : m → e → ℝ) :
    attentionDeriv Q K V dQ dK dV i = ∑ j, attentionProbs Q K i j • dV j +
      ∑ j, (attentionProbs Q K i j * (attentionScores dQ K i j + attentionScores Q dK i j)) •
        (V j - attention Q K V i) := by
  classical
  rw [attentionDeriv_def, attention_def, ← sum_softmaxJacobian_mulVec_smul]
  simp only [softmaxJacobian_mulVec, dotProduct]

variable [Fintype e]

/-- The backward map to the scores is `G_ij = P_ij (dO_i ⬝ᵥ V_j - Σ_l P_il (dO_i ⬝ᵥ V_l))`. -/
theorem attentionBackScores_apply (dO : n → e → ℝ) (j : m) :
    attentionBackScores Q K V dO i j =
      attentionProbs Q K i j * (dO i ⬝ᵥ V j - ∑ l, attentionProbs Q K i l * (dO i ⬝ᵥ V l)) := by
  rw [attentionBackScores.eq_def]

/-- Row `i` of the backward map to the queries is `(√(card d))⁻¹ Σ_j G_ij K_j`. -/
theorem attentionBackQ_def (dO : n → e → ℝ) :
    attentionBackQ Q K V dO i =
      (√(Fintype.card d : ℝ))⁻¹ • ∑ j, attentionBackScores Q K V dO i j • K j := by
  rw [attentionBackQ.eq_def]

/-- Row `j` of the backward map to the keys is `(√(card d))⁻¹ Σ_i G_ij Q_i`. -/
theorem attentionBackK_def [Fintype n] (dO : n → e → ℝ) (j : m) :
    attentionBackK Q K V dO j =
      (√(Fintype.card d : ℝ))⁻¹ • ∑ i, attentionBackScores Q K V dO i j • Q i := by
  rw [attentionBackK.eq_def]

omit [Fintype e] in
/-- Row `j` of the backward map to the values is `Σ_i P_ij dO_i`. -/
theorem attentionBackV_def [Fintype n] (dO : n → e → ℝ) (j : m) :
    attentionBackV Q K dO j = ∑ i, attentionProbs Q K i j • dO i := by
  rw [attentionBackV.eq_def]

end Basic

/-! ### The derivative -/

section Deriv

variable [Finite n] [Fintype d] [Finite e]

/-- The derivative of a score `S_ij` in the direction `(dQ, dK, dV)` is
`dQ_i ⬝ᵥ K_j / √d + Q_i ⬝ᵥ dK_j / √d`. -/
private theorem hasFDerivAt_attentionScores [Finite m] (Q : n → d → ℝ) (K : m → d → ℝ)
    (V : m → e → ℝ) (i : n) (j : m) :
    ∃ L : (n → d → ℝ) × (m → d → ℝ) × (m → e → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun x : (n → d → ℝ) × (m → d → ℝ) × (m → e → ℝ) ↦
        attentionScores x.1 x.2.1 i j) L (Q, K, V) ∧
      ∀ dx, L dx = attentionScores dx.1 K i j + attentionScores Q dx.2.1 i j := by
  cases nonempty_fintype n
  cases nonempty_fintype m
  cases nonempty_fintype e
  have hQ (a : d) := (hasFDerivAt_apply (𝕜 := ℝ) a (Q i)).comp (Q, K, V)
    ((hasFDerivAt_apply i Q).comp (Q, K, V) (hasFDerivAt_fst (𝕜 := ℝ) (p := (Q, (K, V)))))
  have hK (a : d) := (hasFDerivAt_apply (𝕜 := ℝ) a (K j)).comp (Q, K, V)
    ((hasFDerivAt_apply j K).comp (Q, K, V)
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (Q, (K, V)))).fst)
  have h := HasFDerivAt.mul_const
    (HasFDerivAt.fun_sum (u := Finset.univ) fun a _ ↦ (hQ a).fun_mul (hK a))
    (√(Fintype.card d : ℝ))⁻¹
  refine ⟨_, by
    simpa only [attentionScores_apply, dotProduct, Function.comp_def, div_eq_mul_inv] using h,
    fun dx ↦ ?_⟩
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, attentionScores_apply, dotProduct, div_eq_mul_inv,
    ← add_mul, ← Finset.sum_add_distrib, mul_comm (√(Fintype.card d : ℝ))⁻¹]
  exact congrArg (· * _) (Finset.sum_congr rfl fun a _ ↦ by ring)

variable [Fintype m]

/-- One row of attention has a derivative, given by `TauCeti.attentionDeriv`. -/
private theorem hasFDerivAt_attention_row (Q : n → d → ℝ) (K : m → d → ℝ) (V : m → e → ℝ)
    (i : n) :
    ∃ L : (n → d → ℝ) × (m → d → ℝ) × (m → e → ℝ) →L[ℝ] e → ℝ,
      HasFDerivAt (fun x : (n → d → ℝ) × (m → d → ℝ) × (m → e → ℝ) ↦
        attention x.1 x.2.1 x.2.2 i) L (Q, K, V) ∧
      ∀ dx, L dx = attentionDeriv Q K V dx.1 dx.2.1 dx.2.2 i := by
  classical
  cases nonempty_fintype n
  cases nonempty_fintype e
  choose S hS hSL using fun j ↦ hasFDerivAt_attentionScores Q K V i j
  have hP := (hasFDerivAt_softmax (attentionScores Q K i)).comp (Q, K, V) (hasFDerivAt_pi.2 hS)
  have hV (j : m) := (hasFDerivAt_apply (𝕜 := ℝ) j V).comp (Q, K, V)
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (Q, (K, V)))).snd
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
    ((hasFDerivAt_apply j _).comp (Q, K, V) hP).fun_smul (hV j)
  refine ⟨_, by simpa only [attention_def, attentionProbs_def, Function.comp_def] using h,
    fun dx ↦ ?_⟩
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', toLin'_apply', mulVecLin_apply,
    ContinuousLinearMap.coe_pi', ContinuousLinearMap.coe_snd', softmaxJacobian_mulVec, hSL,
    Finset.sum_add_distrib, attentionDeriv_def, ← attentionProbs_def, dotProduct]

/-- The derivative of attention at `(Q, K, V)`, bundled as a continuous linear map of the
direction `(dQ, dK, dV)`: its value is `attentionDeriv Q K V dQ dK dV`. -/
def attentionDerivCLM (Q : n → d → ℝ) (K : m → d → ℝ) (V : m → e → ℝ) :
    (n → d → ℝ) × (m → d → ℝ) × (m → e → ℝ) →L[ℝ] n → e → ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun dx ↦ attentionDeriv Q K V dx.1 dx.2.1 dx.2.2
      map_add' := fun dx dy ↦ funext fun i ↦ by
        obtain ⟨L, -, hL⟩ := hasFDerivAt_attention_row Q K V i
        simpa only [hL, Pi.add_apply] using map_add L dx dy
      map_smul' := fun c dx ↦ funext fun i ↦ by
        obtain ⟨L, -, hL⟩ := hasFDerivAt_attention_row Q K V i
        simpa only [hL, RingHom.id_apply, Pi.smul_apply] using map_smul L c dx }

/-- The bundled derivative of attention applied to `(dQ, dK, dV)` is
`attentionDeriv Q K V dQ dK dV`. -/
@[simp]
theorem attentionDerivCLM_apply (Q : n → d → ℝ) (K : m → d → ℝ) (V : m → e → ℝ)
    (dQ : n → d → ℝ) (dK : m → d → ℝ) (dV : m → e → ℝ) :
    attentionDerivCLM Q K V (dQ, dK, dV) = attentionDeriv Q K V dQ dK dV := by
  rw [attentionDerivCLM.eq_def, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk]

/-- **The derivative of attention.** At `(Q, K, V)`, the map `(Q, K, V) ↦ attention Q K V` has
derivative `attentionDerivCLM Q K V`, which sends the direction `(dQ, dK, dV)` to
`attentionDeriv Q K V dQ dK dV`, that is `P dV + (P ⊙ (dS - rowsum (P ⊙ dS) 1ᵀ)) V` with
`dS = dQ Kᵀ / √d + Q dKᵀ / √d`. -/
theorem hasFDerivAt_attention (Q : n → d → ℝ) (K : m → d → ℝ) (V : m → e → ℝ) :
    HasFDerivAt (fun x : (n → d → ℝ) × (m → d → ℝ) × (m → e → ℝ) ↦ attention x.1 x.2.1 x.2.2)
      (attentionDerivCLM Q K V) (Q, K, V) := by
  cases nonempty_fintype n
  cases nonempty_fintype e
  refine hasFDerivAt_pi'.2 fun i ↦ ?_
  obtain ⟨L, hL, hLe⟩ := hasFDerivAt_attention_row Q K V i
  refine hL.congr_fderiv (ContinuousLinearMap.ext fun ⟨dQ, dK, dV⟩ ↦ ?_)
  rw [hLe, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    attentionDerivCLM_apply]

/-- Scaled dot-product attention is differentiable in the queries, keys and values. -/
theorem differentiable_attention :
    Differentiable ℝ (fun x : (n → d → ℝ) × (m → d → ℝ) × (m → e → ℝ) ↦
      attention x.1 x.2.1 x.2.2) := fun x ↦
  (hasFDerivAt_attention x.1 x.2.1 x.2.2).differentiableAt

/-- The derivative of `(Q, K, V) ↦ attention Q K V` in the direction `(dQ, dK, dV)` is
`attentionDeriv Q K V dQ dK dV`. -/
theorem fderiv_attention_apply (Q : n → d → ℝ) (K : m → d → ℝ) (V : m → e → ℝ)
    (dQ : n → d → ℝ) (dK : m → d → ℝ) (dV : m → e → ℝ) :
    fderiv ℝ (fun x : (n → d → ℝ) × (m → d → ℝ) × (m → e → ℝ) ↦ attention x.1 x.2.1 x.2.2)
      (Q, K, V) (dQ, dK, dV) = attentionDeriv Q K V dQ dK dV := by
  rw [(hasFDerivAt_attention Q K V).fderiv, attentionDerivCLM_apply]

end Deriv

/-! ### The backward maps -/

section Backward

variable [Fintype n] [Fintype m] [Fintype d] [Fintype e]

/-- **The backward maps are the transpose of the derivative.** For every output cotangent `dO`,
pairing the derivative of attention in the direction `(dQ, dK, dV)` with `dO` gives
`Σ dQ ⊙ ∂Q + Σ dK ⊙ ∂K + Σ dV ⊙ ∂V`, with `∂Q`, `∂K`, `∂V` the backward maps. -/
theorem sum_attentionDeriv_dotProduct (Q : n → d → ℝ) (K : m → d → ℝ) (V : m → e → ℝ)
    (dQ : n → d → ℝ) (dK : m → d → ℝ) (dV : m → e → ℝ) (dO : n → e → ℝ) :
    ∑ i, attentionDeriv Q K V dQ dK dV i ⬝ᵥ dO i =
      ∑ i, dQ i ⬝ᵥ attentionBackQ Q K V dO i + ∑ j, dK j ⬝ᵥ attentionBackK Q K V dO j +
        ∑ j, dV j ⬝ᵥ attentionBackV Q K dO j := by
  -- Row `i` of the pairing is `Σ_j P_ij (dV_j ⬝ᵥ dO_i) + Σ_j dS_ij G_ij`: the term
  -- `Σ_j P_ij (dS_ij - Σ_l P_il dS_il) (V_j ⬝ᵥ dO_i)` is `(J dS_i) ⬝ᵥ w` with `w_j = dO_i ⬝ᵥ V_j`
  -- and `J = softmaxJacobian P_i`, and `G_i = J w` because `J` is symmetric.
  have hrow (i : n) : attentionDeriv Q K V dQ dK dV i ⬝ᵥ dO i =
      ∑ j, attentionProbs Q K i j * (dV j ⬝ᵥ dO i) +
        ∑ j, (attentionScores dQ K i j + attentionScores Q dK i j) *
          attentionBackScores Q K V dO i j := by
    classical
    have hJ : (softmaxJacobian (attentionProbs Q K i)).IsSymm := by
      rw [softmaxJacobian_def]
      exact (isSymm_diagonal _).sub (transpose_vecMulVec _ _)
    have h := hJ.dotProduct_mulVec_comm
      (x := fun j ↦ dO i ⬝ᵥ V j) (y := fun j ↦ attentionScores dQ K i j + attentionScores Q dK i j)
    rw [softmaxJacobian_mulVec, softmaxJacobian_mulVec] at h
    rw [attentionDeriv_def, add_dotProduct, sum_dotProduct, sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul, attentionBackScores_apply,
      dotProduct_comm (V _) (dO i)]
    congr 1
    convert h using 1
    · simp only [dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    · simp only [dotProduct]
  simp only [hrow, Finset.sum_add_distrib]
  simp only [attentionBackQ_def, attentionBackK_def, attentionBackV_def, dotProduct_smul,
    dotProduct_sum, smul_eq_mul, Finset.mul_sum]
  -- Put the key and value sums in the order `Σ_i Σ_j` of the query sum.
  have hK :
      ∑ j, ∑ i, (√(Fintype.card d : ℝ))⁻¹ * (attentionBackScores Q K V dO i j * dK j ⬝ᵥ Q i) =
        ∑ i, ∑ j, (√(Fintype.card d : ℝ))⁻¹ * (attentionBackScores Q K V dO i j * dK j ⬝ᵥ Q i) :=
    Finset.sum_comm
  have hV : ∑ j, ∑ i, attentionProbs Q K i j * dV j ⬝ᵥ dO i =
      ∑ i, ∑ j, attentionProbs Q K i j * dV j ⬝ᵥ dO i :=
    Finset.sum_comm
  rw [hK, hV]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [attentionScores_apply, dotProduct_comm (dK j) (Q i), dotProduct_comm (dV j) (dO i)]
  ring

end Backward

/-! ### Dot-product self-attention is not Lipschitz -/

section NotLipschitz

variable {k : Type*} [Fintype n] [Fintype d] [Fintype k]

/-- The derivative of dot-product self-attention `X ↦ attention (X W_Q) (X W_K) (X W_V)` is the
derivative of attention at `(X W_Q, X W_K, X W_V)` in the direction `(H W_Q, H W_K, H W_V)`. -/
private theorem fderiv_attention_vecMul_apply [Finite e] (WQ WK : Matrix d k ℝ)
    (WV : Matrix d e ℝ) (X H : n → d → ℝ) :
    fderiv ℝ (fun X : n → d → ℝ ↦
        attention (fun i ↦ X i ᵥ* WQ) (fun i ↦ X i ᵥ* WK) (fun i ↦ X i ᵥ* WV)) X H =
      attentionDeriv (fun i ↦ X i ᵥ* WQ) (fun i ↦ X i ᵥ* WK) (fun i ↦ X i ᵥ* WV)
        (fun i ↦ H i ᵥ* WQ) (fun i ↦ H i ᵥ* WK) (fun i ↦ H i ᵥ* WV) := by
  cases nonempty_fintype e
  -- `X ↦ X W` is the continuous linear map multiplying every row by `W`.
  let L (W : Matrix d k ℝ) : (n → d → ℝ) →L[ℝ] n → k → ℝ :=
    ContinuousLinearMap.piMap fun _ ↦ LinearMap.toContinuousLinearMap W.vecMulLinear
  let LV : (n → d → ℝ) →L[ℝ] n → e → ℝ :=
    ContinuousLinearMap.piMap fun _ ↦ LinearMap.toContinuousLinearMap WV.vecMulLinear
  let P := (L WQ).prod ((L WK).prod LV)
  have hP (Y : n → d → ℝ) :
      P Y = ((fun i ↦ Y i ᵥ* WQ), (fun i ↦ Y i ᵥ* WK), (fun i ↦ Y i ᵥ* WV)) := by
    simp [P, L, LV, funext_iff, Pi.map_apply]
  have hg := hasFDerivAt_attention (fun i ↦ X i ᵥ* WQ) (fun i ↦ X i ᵥ* WK) (fun i ↦ X i ᵥ* WV)
  rw [← hP X] at hg
  have hf : (fun X : n → d → ℝ ↦
      attention (fun i ↦ X i ᵥ* WQ) (fun i ↦ X i ᵥ* WK) (fun i ↦ X i ᵥ* WV)) =
      (fun x : (n → k → ℝ) × (n → k → ℝ) × (n → e → ℝ) ↦ attention x.1 x.2.1 x.2.2) ∘ P :=
    funext fun Y ↦ by rw [Function.comp_apply, hP]
  rw [hf, (hg.comp X P.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, hP,
    attentionDerivCLM_apply]

/-- At the token matrix whose only nonzero row is row `i₁`, equal to `r • u`, every score of a
query `i₀ ≠ i₁` vanishes, so its weights are uniform `1 / N`. In the direction whose only nonzero
row is row `i₀`, equal to `v`, entry `(i₀, c)` of the derivative of dot-product self-attention is
`N⁻¹ (v W_V)_c` plus `r²` times a coefficient that does not depend on `r`. -/
private theorem attentionDeriv_vecMul_single_apply [DecidableEq n] {i₀ i₁ : n} (h : i₀ ≠ i₁)
    (WQ WK : Matrix d k ℝ) (WV : Matrix d e ℝ) (u v : d → ℝ) (r : ℝ) (c : e) :
    attentionDeriv (fun i ↦ (Pi.single i₁ (r • u) : n → d → ℝ) i ᵥ* WQ)
        (fun i ↦ (Pi.single i₁ (r • u) : n → d → ℝ) i ᵥ* WK)
        (fun i ↦ (Pi.single i₁ (r • u) : n → d → ℝ) i ᵥ* WV)
        (fun i ↦ (Pi.single i₀ v : n → d → ℝ) i ᵥ* WQ)
        (fun i ↦ (Pi.single i₀ v : n → d → ℝ) i ᵥ* WK)
        (fun i ↦ (Pi.single i₀ v : n → d → ℝ) i ᵥ* WV) i₀ c =
      (Fintype.card n : ℝ)⁻¹ * (v ᵥ* WV) c +
        r ^ 2 * ((Fintype.card n : ℝ)⁻¹ * (1 - (Fintype.card n : ℝ)⁻¹) *
          ((v ᵥ* WQ) ⬝ᵥ (u ᵥ* WK) / √(Fintype.card k : ℝ)) * (u ᵥ* WV) c) := by
  have hP (j : n) : attentionProbs (fun i ↦ (Pi.single i₁ (r • u) : n → d → ℝ) i ᵥ* WQ)
      (fun i ↦ (Pi.single i₁ (r • u) : n → d → ℝ) i ᵥ* WK) i₀ j = (Fintype.card n : ℝ)⁻¹ := by
    simp [attentionProbs_def, softmax_apply, attentionScores_apply, h]
  simp only [attentionDeriv_def, hP]
  simp [Pi.single_apply, apply_ite (· ᵥ* WV), apply_ite (· ᵥ* WK), apply_ite (v ᵥ* WQ ⬝ᵥ ·),
    smul_vecMul, attentionScores_apply, h, ite_div]
  ring

/-- **The derivative of dot-product self-attention is unbounded.** With at least two tokens, if
`W_Q W_Kᵀ ≠ 0` and `W_V ≠ 0`, then the derivative of self-attention
`X ↦ attention (X W_Q) (X W_K) (X W_V)` has unbounded operator norm for the sup norm. -/
theorem not_bddAbove_range_norm_fderiv_attention_vecMul [Fintype e] (hn : 2 ≤ Fintype.card n)
    {WQ WK : Matrix d k ℝ} {WV : Matrix d e ℝ} (hQK : WQ * WKᵀ ≠ 0) (hV : WV ≠ 0) :
    ¬ BddAbove (Set.range fun X : n → d → ℝ ↦ ‖fderiv ℝ (fun X : n → d → ℝ ↦
      attention (fun i ↦ X i ᵥ* WQ) (fun i ↦ X i ᵥ* WK) (fun i ↦ X i ᵥ* WV)) X‖) := by
  classical
  rintro ⟨C, hC⟩
  obtain ⟨u, v, c, huvc⟩ := exists_dotProduct_mulVec_mul_vecMul_ne_zero hQK hV
  rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose] at huvc
  obtain ⟨i₀, i₁, h⟩ := Fintype.exists_pair_of_one_lt_card hn
  have hk : Nonempty k := nonempty_of_mul_ne_zero hQK
  have h1 : (1 : ℝ) < Fintype.card n := by exact_mod_cast hn
  set β := (Fintype.card n : ℝ)⁻¹ * (1 - (Fintype.card n : ℝ)⁻¹) *
    ((v ᵥ* WQ) ⬝ᵥ (u ᵥ* WK) / √(Fintype.card k : ℝ)) * (u ᵥ* WV) c
  have hβ : β ≠ 0 := by
    have hN : (Fintype.card n : ℝ)⁻¹ ≠ 0 := (inv_pos.2 (by linarith)).ne'
    have hN' : 1 - (Fintype.card n : ℝ)⁻¹ ≠ 0 := sub_ne_zero.2 (inv_lt_one_of_one_lt₀ h1).ne'
    have hsk : √(Fintype.card k : ℝ) ≠ 0 := by positivity
    rw [mul_ne_zero_iff] at huvc
    simp [β, hN, hN', hsk, huvc]
  set H : n → d → ℝ := Pi.single i₀ v
  set α := (Fintype.card n : ℝ)⁻¹ * (v ᵥ* WV) c
  -- At `X_r = Pi.single i₁ (r • u)`, entry `(i₀, c)` of the derivative in the direction `H` is
  -- `α + r² β`, and it is at most `C ‖H‖`.
  have hbound (r : ℝ) : |α + r ^ 2 * β| ≤ C * ‖H‖ := by
    have h' := (norm_le_pi_norm (fderiv ℝ (fun X : n → d → ℝ ↦ attention (fun i ↦ X i ᵥ* WQ)
      (fun i ↦ X i ᵥ* WK) (fun i ↦ X i ᵥ* WV)) (Pi.single i₁ (r • u)) H i₀) c).trans
      ((norm_le_pi_norm _ i₀).trans (((fderiv ℝ _ _).le_opNorm H).trans
        (mul_le_mul_of_nonneg_right (hC ⟨_, rfl⟩) (norm_nonneg H))))
    rwa [fderiv_attention_vecMul_apply, attentionDeriv_vecMul_single_apply h,
      Real.norm_eq_abs] at h'
  -- Since `β ≠ 0`, `|α + r² β|` tends to infinity with `r`, contradicting this bound.
  have hlim : Filter.Tendsto (fun r : ℝ ↦ |α + r ^ 2 * β|) Filter.atTop Filter.atTop := by
    rcases hβ.lt_or_gt with hβ | hβ
    · exact Filter.tendsto_abs_atBot_atTop.comp (Filter.tendsto_atBot_add_const_left _ α
        ((Filter.tendsto_pow_atTop two_ne_zero).atTop_mul_const_of_neg hβ))
    · exact Filter.tendsto_abs_atTop_atTop.comp (Filter.tendsto_atTop_add_const_left _ α
        ((Filter.tendsto_pow_atTop two_ne_zero).atTop_mul_const hβ))
  exact Filter.not_bddAbove_of_tendsto_atTop hlim ⟨C * ‖H‖, Set.forall_mem_range.2 hbound⟩

/-- **Dot-product self-attention is not Lipschitz.** With at least two tokens, if
`W_Q W_Kᵀ ≠ 0` and `W_V ≠ 0`, then self-attention `X ↦ attention (X W_Q) (X W_K) (X W_V)` is not
`K`-Lipschitz for the sup norm, whatever `K`. -/
theorem not_lipschitzWith_attention_vecMul [Fintype e] (hn : 2 ≤ Fintype.card n)
    {WQ WK : Matrix d k ℝ} {WV : Matrix d e ℝ} (hQK : WQ * WKᵀ ≠ 0) (hV : WV ≠ 0)
    (K : NNReal) : ¬ LipschitzWith K (fun X : n → d → ℝ ↦
      attention (fun i ↦ X i ᵥ* WQ) (fun i ↦ X i ᵥ* WK) (fun i ↦ X i ᵥ* WV)) := fun hK ↦
  not_bddAbove_range_norm_fderiv_attention_vecMul hn hQK hV
    ⟨K, Set.forall_mem_range.2 fun _ ↦ norm_fderiv_le_of_lipschitz ℝ hK⟩

end NotLipschitz

end TauCeti
