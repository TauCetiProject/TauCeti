/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Optimization.ProximalMap.Basic
public import TauCeti.Statistics.Nonparametric.GaussianSequence.SoftThreshold
import TauCeti.Analysis.InnerProductSpace.Euclidean.Sparsity

/-!
# Soft thresholding is the proximal map of the `ℓ¹` norm

For `λ ≥ 0` the proximal map of `u ↦ λ ∑ i, |u i|` on `EuclideanSpace ℝ ι` with step `η > 0`
applies the soft threshold `y ↦ sign y · (|y| - η λ)₊` to each coordinate
(`TauCeti.prox_mul_sum_abs_apply`). On `ℝ` this is the proximal map of `λ |·|`
(`TauCeti.prox_mul_abs`). It is what makes proximal gradient descent explicit on the lasso, where
it is the iterative shrinkage-thresholding algorithm.

Both follow from the characterization of soft thresholding by subgradients,
`TauCeti.eq_softThreshold_iff`, and the subdifferentials of `λ |·|` and `λ ‖·‖₁`
(`Real.forall_mul_sub_le_mul_abs_sub_abs_iff`,
`EuclideanSpace.mem_subdifferential_restrictedL1Norm_iff`).

## References

* A. Beck, *First-order methods in optimization*, SIAM, 2017, Example 6.8.
-/

public section

open Pointwise
open scoped RealInnerProductSpace

namespace TauCeti

/-- **The proximal map of the `ℓ¹` norm is soft thresholding.** For `λ ≥ 0` and `η > 0`, the
`i`-th coordinate of the proximal map of `u ↦ λ ∑ j, |u j|` with step `η` at `x` is the soft
threshold of `x i` at level `η λ`. -/
theorem prox_mul_sum_abs_apply {ι : Type*} [Fintype ι] {lam η : ℝ} (hlam : 0 ≤ lam) (hη : 0 < η)
    (x : EuclideanSpace ℝ ι) (i : ι) :
    prox (fun u : EuclideanSpace ℝ ι ↦ ((lam * ∑ j, |u j| : ℝ) : EReal)) η x i =
      softThreshold (η * lam) (x i) := by
  rw [prox_eq_of_mem_subdifferential (p := WithLp.toLp 2 fun j ↦ softThreshold (η * lam) (x j)) hη]
  rw [← Set.mem_smul_set_iff_inv_smul_mem₀ hη.ne',
    ← subdifferential_coe_const_mul _ hη fun u : EuclideanSpace ℝ ι ↦ lam * ∑ j, |u j|]
  simp_rw [← mul_assoc, ← EuclideanSpace.restrictedL1Norm_def]
  refine (EuclideanSpace.mem_subdifferential_restrictedL1Norm_iff _ _
    (mul_nonneg hη.le hlam)).2 fun j ↦ ?_
  simpa using (eq_softThreshold_iff (z := x j) (mul_nonneg hη.le hlam)).1 rfl

/-- The proximal map of `λ |·|` on `ℝ`, for `λ ≥ 0` and step `η > 0`, is soft thresholding at
level `η λ`. -/
theorem prox_mul_abs {lam η : ℝ} (hlam : 0 ≤ lam) (hη : 0 < η) (x : ℝ) :
    prox (fun u : ℝ ↦ ((lam * |u| : ℝ) : EReal)) η x = softThreshold (η * lam) x := by
  refine prox_eq_of_mem_subdifferential hη ?_
  rw [← Set.mem_smul_set_iff_inv_smul_mem₀ hη.ne',
    ← subdifferential_coe_const_mul _ hη fun u : ℝ ↦ lam * |u|]
  refine (mem_subdifferential_coe_iff _ _).2 fun u ↦ ?_
  have h := (Real.forall_mul_sub_le_mul_abs_sub_abs_iff (mul_nonneg hη.le hlam)).2
    ((eq_softThreshold_iff (z := x) (mul_nonneg hη.le hlam)).1 rfl) u
  rw [innerₗ_apply_apply, RCLike.inner_apply', conj_trivial]
  linear_combination h

end TauCeti
