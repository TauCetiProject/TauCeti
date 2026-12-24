/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import TauCeti.Analysis.SpecialFunctions.Softmax.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import TauCeti.Analysis.InnerProductSpace.CompleteSquare

/-!
# Softmax means with inner-product scores

Fix finitely many vectors `X j` of a real inner product space and a scale `β`. The map

  `ξ ↦ ∑ j, p_j(ξ) • X j`,  `p(ξ) = softmax (k ↦ β * ⟪X k, ξ⟫)`,

averages the vectors with the softmax of their scaled inner products with `ξ`. It is the update
rule of the modern (continuous) Hopfield network of Ramsauer et al., and the readout of
dot-product attention for one query whose keys and values are both the `X j`.

This file computes its derivative in covariance form: at `ξ`, with `m = ∑ j, p_j • X j` the
weighted mean, it is

  `w ↦ β ∑ j, p_j ⟪X j - m, w⟫ (X j - m)`,

the scale times the covariance operator of the vectors under the weights `p(ξ)`. (For tokens in
`d → ℝ` with the sup norm, the analogous covariance form of the attention derivative is
`TauCeti.fderiv_attentionMean_apply`.) Its operator
norm is therefore at most `|β|` times the weighted variance `∑ j, p_j ‖X j - m‖ ^ 2`, and so at
most `|β| ∑ j, p_j ‖X j - c‖ ^ 2` for every point `c`. With the mean value inequality this bound
makes the map Lipschitz, with a small constant, on convex regions where the weights concentrate
on vectors close to `c`. This is the estimate behind the contraction argument for the fixed
points of the modern Hopfield network near a well-separated stored pattern.

## Main results

* `TauCeti.hasFDerivAt_sum_softmax_inner_smul`: the derivative in covariance form.
* `TauCeti.norm_fderiv_sum_softmax_inner_smul_le`: its operator norm is at most
  `|β| ∑ j, p_j ‖X j - c‖ ^ 2`, for every `c`.

## References

* H. Ramsauer et al., *Hopfield Networks is All You Need*, ICLR 2021, arXiv:2008.02217. The
  update rule is their eq. (3). The proof of their Theorem 4 (Theorem A8 of the appendix) bounds
  the Jacobian of the update to obtain a contraction near a stored pattern, with a different
  constant; the covariance form and the second-moment bound are derived directly here.
-/

public section

noncomputable section

namespace TauCeti

open scoped RealInnerProductSpace

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The derivative of a softmax mean with inner-product scores**, in covariance form. With
`p = softmax (k ↦ β * ⟪X k, ξ⟫)` and `m = ∑ l, p_l • X l`, the map
`ξ ↦ ∑ j, p_j • X j` has derivative `w ↦ β ∑ j, p_j ⟪X j - m, w⟫ (X j - m)` at `ξ`. -/
theorem hasFDerivAt_sum_softmax_inner_smul (X : ι → E) (β : ℝ) (ξ : E) :
    HasFDerivAt (fun ξ ↦ ∑ j, softmax (fun k ↦ β * ⟪X k, ξ⟫) j • X j)
      (β • ∑ j, softmax (fun k ↦ β * ⟪X k, ξ⟫) j •
        (innerSL ℝ (X j - ∑ l, softmax (fun k ↦ β * ⟪X k, ξ⟫) l • X l)).smulRight
          (X j - ∑ l, softmax (fun k ↦ β * ⟪X k, ξ⟫) l • X l)) ξ := by
  -- The scores `ξ ↦ (β * ⟪X k, ξ⟫)_k` form a continuous linear map; apply the chain rule.
  let S : E →L[ℝ] ι → ℝ := ContinuousLinearMap.pi fun k ↦ β • innerSL ℝ (X k)
  have hS (η : E) : S η = fun k ↦ β * ⟪X k, η⟫ := by
    funext k
    simp [S]
  have hfun : (fun η ↦ ∑ j, softmax (fun k ↦ β * ⟪X k, η⟫) j • X j) =
      (fun z ↦ ∑ j, softmax z j • X j) ∘ S := by
    funext η
    rw [Function.comp_apply, hS]
  rw [hfun]
  refine HasFDerivAt.congr_fderiv ((hasFDerivAt_sum_softmax_smul X (S ξ)).comp ξ S.hasFDerivAt)
    (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, hS, ContinuousLinearMap.proj_apply, innerSL_apply_apply, smul_eq_mul]
  set p := softmax fun k ↦ β * ⟪X k, ξ⟫
  set m := ∑ l, p l • X l
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  -- Recentring the scores at `m` changes nothing, because the deviations average to zero.
  have hdev : ∑ j, p j • (X j - m) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, p, sum_softmax, one_smul, m,
      sub_self]
  calc
    ∑ j, (p j * (β * ⟪X j, w⟫)) • (X j - m)
        = ∑ j, (p j * (β * ⟪X j, w⟫)) • (X j - m) - (β * ⟪m, w⟫) • ∑ j, p j • (X j - m) := by
      rw [hdev, smul_zero, sub_zero]
    _ = β • ∑ j, p j • ⟪X j - m, w⟫ • (X j - m) := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_sub_left]
      module

/-- **The derivative of a softmax mean with inner-product scores is bounded by a second
moment.** With `p = softmax (k ↦ β * ⟪X k, ξ⟫)`, the derivative of `ξ ↦ ∑ j, p_j • X j` at `ξ`
has operator norm at most `|β| ∑ j, p_j ‖X j - c‖ ^ 2`, for every point `c`. The smallest of these
bounds, at the weighted mean `c = ∑ j, p_j • X j`, is `|β|` times the weighted variance. -/
theorem norm_fderiv_sum_softmax_inner_smul_le (X : ι → E) (β : ℝ) (ξ c : E) :
    ‖fderiv ℝ (fun ξ ↦ ∑ j, softmax (fun k ↦ β * ⟪X k, ξ⟫) j • X j) ξ‖ ≤
      |β| * ∑ j, softmax (fun k ↦ β * ⟪X k, ξ⟫) j * ‖X j - c‖ ^ 2 := by
  rw [(hasFDerivAt_sum_softmax_inner_smul X β ξ).fderiv]
  set p := softmax fun k ↦ β * ⟪X k, ξ⟫
  set m := ∑ l, p l • X l
  have hp (j : ι) : 0 ≤ p j := (softmax_pos _ j).le
  -- The weighted variance about the mean is at most the second moment about `c`.
  have hvar : ∑ j, p j * ‖X j - m‖ ^ 2 ≤ ∑ j, p j * ‖X j - c‖ ^ 2 := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp
    have h : ∑ j, p j * ‖c - X j‖ ^ 2 = ‖c - m‖ ^ 2 + ∑ j, p j * ‖m - X j‖ ^ 2 :=
      Finset.univ.sum_mul_norm_sub_sq_eq (sum_softmax _) c X
    have hc := sq_nonneg ‖c - m‖
    simp only [norm_sub_rev] at h hc ⊢
    linarith
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (abs_nonneg β) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (sq_nonneg _)))
    fun w ↦ ?_
  simp only [smul_apply, sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    norm_smul, Real.norm_eq_abs]
  calc
    |β| * ‖∑ j, p j • ⟪X j - m, w⟫ • (X j - m)‖
        ≤ |β| * ∑ j, p j * ‖X j - m‖ ^ 2 * ‖w‖ := by
      gcongr
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (hp j), Real.norm_eq_abs]
      have hinner := abs_real_inner_le_norm (X j - m) w
      calc
        p j * (|⟪X j - m, w⟫| * ‖X j - m‖) ≤ p j * (‖X j - m‖ * ‖w‖ * ‖X j - m‖) :=
          mul_le_mul_of_nonneg_left (by gcongr) (hp j)
        _ = p j * ‖X j - m‖ ^ 2 * ‖w‖ := by ring
    _ ≤ |β| * ∑ j, p j * ‖X j - c‖ ^ 2 * ‖w‖ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      gcongr
    _ = |β| * (∑ j, p j * ‖X j - c‖ ^ 2) * ‖w‖ := by
      rw [← Finset.sum_mul, mul_assoc]

end TauCeti
