/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Softmax.GaussianWeights
public import TauCeti.Analysis.SpecialFunctions.Softmax.L2Attention

/-!
# Token-count dependence of the L2 attention bound

The sup-norm Lipschitz bound for tied L2 multi-head attention has a free parameter `c`
subject to `N - 1 ≤ c * exp (c + 1)`, where `N` is the number of tokens. For `N ≥ 1`,
`gaussianWeightBound N` is the least such parameter. For points of a nontrivial real normed
space it is also the sharp Gaussian second-moment bound by
`TauCeti.isGreatest_range_sum_exp_neg_norm_sub_sq_div_mul`.

* `TauCeti.tendsto_gaussianWeightBound_sub_log_sub_log_log` gives the expansion
  `c = log N - log (log N) - 1 + o(1)`. The additive error distinguishes this expansion
  from the first-order equivalent `log N`.
* `TauCeti.lipschitzWith_l2MultiHeadAttention_bound` uses this choice of `c` without a
  side condition, including for the empty token type.
* `TauCeti.tendsto_l2MultiHeadAttentionBound_sub` gives the corresponding expansion for the
  whole bound at fixed weights. This concerns an upper bound, not the optimal Lipschitz
  constant of the attention map.

## References

* H. Kim, G. Papamakarios and A. Mnih, *The Lipschitz constant of self-attention*, ICML 2021,
  arXiv:2006.04710, Theorem 3.2 and Lemma F.2 (the inverse of `c ↦ c * exp (c + 1)`).
-/

public section

noncomputable section

open Filter Real Matrix
open scoped Topology NNReal

namespace TauCeti

section MultiHead

variable {n d k e η : Type*} [Fintype n] [Fintype d] [Fintype k] [Fintype η] [Fintype e]
  (WQ WV : η → Matrix d k ℝ) (WO : Matrix (η × k) e ℝ)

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
