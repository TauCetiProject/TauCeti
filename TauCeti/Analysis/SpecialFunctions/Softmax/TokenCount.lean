/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the Tau Ceti contributors
-/
module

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

/-- The parameter in the Gaussian second-moment bound for `N` tokens. Natural subtraction
makes it zero for `N = 0` as well as `N = 1`. -/
def gaussianWeightBound (N : ℕ) : ℝ :=
  Function.invFun (fun c : ℝ ↦ c * exp (c + 1)) ↑(N - 1)

/-- The Gaussian bound solves the extremal equation, with `N - 1` taken in `ℕ`. -/
@[simp]
theorem gaussianWeightBound_mul_exp (N : ℕ) :
    gaussianWeightBound N * exp (gaussianWeightBound N + 1) = ↑(N - 1) := by
  rw [gaussianWeightBound.eq_def]
  apply Function.invFun_eq (f := fun c : ℝ ↦ c * exp (c + 1))
  let t : ℝ := ↑(N - 1)
  have ht : 0 ≤ t := Nat.cast_nonneg _
  have h : Continuous (fun c : ℝ ↦ c * exp (c + 1)) := by fun_prop
  have hle : t ≤ t * exp (t + 1) := le_mul_of_one_le_right ht (one_le_exp (by positivity))
  obtain ⟨c, -, hc⟩ := intermediate_value_Icc ht h.continuousOn ⟨by simpa using ht, hle⟩
  exact ⟨c, hc⟩

/-- The Gaussian bound is nonnegative for every token count. -/
theorem gaussianWeightBound_nonneg (N : ℕ) : 0 ≤ gaussianWeightBound N := by
  rw [← mul_nonneg_iff_of_pos_right (exp_pos (gaussianWeightBound N + 1)),
    gaussianWeightBound_mul_exp]
  positivity

/-- Admissibility in the Gaussian bound is equivalent to being at least the root.
For `N > 0`, `Nat.cast_pred` converts the right side to the real inequality. -/
theorem gaussianWeightBound_le_iff {N : ℕ} {c : ℝ} :
    gaussianWeightBound N ≤ c ↔ (↑(N - 1) : ℝ) ≤ c * exp (c + 1) := by
  have h := gaussianWeightBound_nonneg N
  rw [← gaussianWeightBound_mul_exp]
  constructor
  · intro hle
    exact mul_le_mul hle (by gcongr) (exp_pos _).le (h.trans hle)
  · intro hle
    have hc : 0 ≤ c := (mul_nonneg_iff_of_pos_right (exp_pos _)).1
      ((mul_nonneg h (exp_pos _).le).trans hle)
    by_contra! hlt
    exact hle.not_gt (mul_lt_mul_of_nonneg hlt (by gcongr) hc (exp_pos _).le)

/-- The extremal equation characterizes the Gaussian bound uniquely. -/
theorem gaussianWeightBound_eq_iff {N : ℕ} {c : ℝ} :
    gaussianWeightBound N = c ↔ c * exp (c + 1) = ↑(N - 1) := by
  constructor
  · rintro rfl
    exact gaussianWeightBound_mul_exp N
  · intro hc
    refine le_antisymm (gaussianWeightBound_le_iff.2 hc.ge) (le_of_not_gt fun hlt ↦ ?_)
    have h := mul_lt_mul_of_nonneg hlt (exp_lt_exp.2 (add_lt_add_left hlt 1))
      (gaussianWeightBound_nonneg N) (exp_pos _).le
    rw [gaussianWeightBound_mul_exp, hc] at h
    exact h.false

/-- The empty token sequence uses parameter zero. -/
@[simp]
theorem gaussianWeightBound_zero : gaussianWeightBound 0 = 0 := by
  simp [gaussianWeightBound_eq_iff]

/-- With one token the Gaussian second moment is bounded by zero. -/
@[simp]
theorem gaussianWeightBound_one : gaussianWeightBound 1 = 0 := by
  simp [gaussianWeightBound_eq_iff]

/-- The sharp Gaussian second-moment bound grows without bound with the token count. -/
theorem tendsto_gaussianWeightBound_atTop : Tendsto gaussianWeightBound atTop atTop := by
  have h : Tendsto (fun N : ℕ ↦ (↑(N - 1) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1)
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [h.eventually (eventually_gt_atTop (b * exp (b + 1)))] with N hN
  exact le_of_not_gt fun hlt ↦ hN.not_ge (gaussianWeightBound_le_iff.1 hlt.le)

/-- The second-order expansion of the sharp Gaussian bound:
`gaussianWeightBound N = log N - log (log N) - 1 + o(1)`. -/
theorem tendsto_gaussianWeightBound_sub_log_sub_log_log :
    Tendsto (fun N : ℕ ↦ gaussianWeightBound N - (log N - log (log N))) atTop (𝓝 (-1)) := by
  have hc := tendsto_gaussianWeightBound_atTop
  have hshift : Tendsto (fun N : ℕ ↦ log (N - 1 : ℝ) - log N) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (tendsto_log_comp_add_sub_log (-1)).comp tendsto_natCast_atTop_atTop
  -- Taking logs of the equation gives `log (N - 1) = log c + c + 1`.
  have heq : ∀ᶠ N : ℕ in atTop,
      log (N - 1 : ℝ) = log (gaussianWeightBound N) + (gaussianWeightBound N + 1) := by
    filter_upwards [eventually_gt_atTop 0, hc.eventually (eventually_gt_atTop 0)] with N hN hpos
    rw [← Nat.cast_pred hN, ← gaussianWeightBound_mul_exp, log_mul hpos.ne' (exp_ne_zero _),
      log_exp]
  -- First recover `log N / c → 1`, so the difference of their logs tends to zero.
  have hratio : Tendsto (fun N : ℕ ↦ log N / gaussianWeightBound N) atTop (𝓝 1) := by
    have hsmall := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hc
    have h := (hsmall.add ((hshift.const_sub 1).div_atTop hc)).const_add 1
    rw [zero_add, add_zero] at h
    refine h.congr' ?_
    filter_upwards [heq, hc.eventually (eventually_gt_atTop 0)] with N hN hpos
    simp only [Function.comp_apply, id_eq, hN]
    field_simp
    ring
  have h := (hshift.add (hratio.log one_ne_zero)).sub_const 1
  rw [log_one, zero_add, zero_sub] at h
  refine h.congr' ?_
  filter_upwards [heq, hc.eventually (eventually_gt_atTop 0), eventually_gt_atTop 1]
    with N hN hpos hN1
  have hlog : 0 < log N := log_pos (by exact_mod_cast hN1)
  rw [log_div hlog.ne' hpos.ne', hN]
  ring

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
