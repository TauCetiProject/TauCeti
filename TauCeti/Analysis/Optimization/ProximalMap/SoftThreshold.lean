/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Optimization.ProximalMap.Basic
public import TauCeti.Statistics.Nonparametric.GaussianSequence.SoftThreshold

/-!
# Soft thresholding is the proximal map of the `ℓ¹` norm

For `λ ≥ 0` the proximal map of `u ↦ λ ∑ i, |u i|` on `EuclideanSpace ℝ ι` with step `η > 0`
applies the soft threshold `y ↦ sign y · (|y| - η λ)₊` to each coordinate
(`TauCeti.prox_mul_sum_abs_apply`). On `ℝ` this is the proximal map of `λ |·|`
(`TauCeti.prox_mul_abs`). It is what makes proximal gradient descent explicit on the lasso, where
it is the iterative shrinkage-thresholding algorithm.

Both follow from the subgradient inequality of `λ |·|` at a thresholded point,
`TauCeti.mul_abs_softThreshold_add_le`.

## References

* A. Beck, *First-order methods in optimization*, SIAM, 2017, Example 6.8.
-/

public section

open scoped RealInnerProductSpace

namespace TauCeti

/-- The residual of soft thresholding `x` at level `η λ`, divided by `η`, is a subgradient of
`λ |·|` at the thresholded point. -/
private theorem mul_abs_softThreshold_add_mul_le {lam η : ℝ} (hlam : 0 ≤ lam) (hη : 0 < η)
    (x u : ℝ) :
    lam * |softThreshold (η * lam) x| +
      (u - softThreshold (η * lam) x) * (η⁻¹ * (x - softThreshold (η * lam) x)) ≤ lam * |u| := by
  -- Divide the inequality at level `η λ` by `η`.
  have h := mul_abs_softThreshold_add_le (mul_nonneg hη.le hlam) x u
  refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ (h.trans_eq (mul_assoc ..))) hη
  field

/-- **The proximal map of the `ℓ¹` norm is soft thresholding.** For `λ ≥ 0` and `η > 0`, the
`i`-th coordinate of the proximal map of `u ↦ λ ∑ j, |u j|` with step `η` at `x` is the soft
threshold of `x i` at level `η λ`. -/
theorem prox_mul_sum_abs_apply {ι : Type*} [Fintype ι] {lam η : ℝ} (hlam : 0 ≤ lam) (hη : 0 < η)
    (x : EuclideanSpace ℝ ι) (i : ι) :
    prox (fun u : EuclideanSpace ℝ ι ↦ ((lam * ∑ j, |u j| : ℝ) : EReal)) η x i =
      softThreshold (η * lam) (x i) := by
  rw [prox_eq_of_mem_subdifferential (p := WithLp.toLp 2 fun j ↦ softThreshold (η * lam) (x j)) hη]
  refine (mem_subdifferential_coe_iff _ _).2 fun u ↦ ?_
  simp only [innerₗ_apply_apply, PiLp.inner_apply, PiLp.sub_apply, PiLp.smul_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simpa [mul_comm] using mul_abs_softThreshold_add_mul_le hlam hη (x j) (u j)

/-- The proximal map of `λ |·|` on `ℝ`, for `λ ≥ 0` and step `η > 0`, is soft thresholding at
level `η λ`. -/
theorem prox_mul_abs {lam η : ℝ} (hlam : 0 ≤ lam) (hη : 0 < η) (x : ℝ) :
    prox (fun u : ℝ ↦ ((lam * |u| : ℝ) : EReal)) η x = softThreshold (η * lam) x := by
  refine prox_eq_of_mem_subdifferential hη ((mem_subdifferential_coe_iff _ _).2 fun u ↦ ?_)
  rw [innerₗ_apply_apply, RCLike.inner_apply', conj_trivial, smul_eq_mul]
  exact mul_abs_softThreshold_add_mul_le hlam hη x u

end TauCeti
