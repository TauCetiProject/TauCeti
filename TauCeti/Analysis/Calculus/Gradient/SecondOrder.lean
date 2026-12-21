/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.InnerProductSpace.RelativeNormBound

/-!
# Second-order bounds from a linear approximation of the gradient

If the gradient of a real function `f` is approximated on a convex set by a fixed continuous
linear map `H`, in the sense of Mathlib's `ApproximatesLinearOn`, then `f` is bounded there by its
second-order model with the quadratic term `⟪H d, d⟫ / 2`. The map `H` need not be symmetric and
need not be a Hessian of `f`.

## Main statements

* `ApproximatesLinearOn.le_add_inner_gradient_add_inner_div_two`: the second-order upper bound.
-/

public section

open scoped Gradient InnerProductSpace NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Second-order upper bound from a gradient estimate.** Let `f` be differentiable at every point
of a convex set `s`, on which `‖∇ f y - ∇ f z - H (y - z)‖ ≤ ε ‖y - z‖`. Then
`f y ≤ f z + ⟪∇ f z, y - z⟫ + ⟪H (y - z), y - z⟫ / 2 + ε / 2 * ‖y - z‖²` for `y`, `z` in `s`. -/
theorem ApproximatesLinearOn.le_add_inner_gradient_add_inner_div_two {f : E → ℝ} {H : E →L[ℝ] E}
    {s : Set E} {ε : ℝ≥0} (hH : ApproximatesLinearOn (∇ f) H s ε) (hs : Convex ℝ s)
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x) {y z : E} (hy : y ∈ s) (hz : z ∈ s) :
    f y ≤ f z + ⟪∇ f z, y - z⟫_ℝ + ⟪H (y - z), y - z⟫_ℝ / 2 + ε / 2 * ‖y - z‖ ^ 2 := by
  set d := y - z
  have hseg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : z + t • d ∈ s :=
    hs.add_smul_sub_mem hz hy ht
  -- `φ t = f (z + t d) - t ⟪∇ f z, d⟫ - (t² / 2) ⟪H d, d⟫` has derivative
  -- `⟪∇ f (z + t d) - ∇ f z - H (t d), d⟫`, of size at most `ε ‖d‖² t` for `t ∈ [0, 1]`
  let φ : ℝ → ℝ := fun t ↦ f (z + t • d) - t * ⟪∇ f z, d⟫_ℝ - t ^ 2 / 2 * ⟪H d, d⟫_ℝ
  have hderiv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt φ ⟪∇ f (z + t • d) - ∇ f z - H (t • d), d⟫_ℝ t := by
    have hline : HasDerivAt (fun t : ℝ ↦ z + t • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add z
    have hcomp : HasDerivAt (fun t : ℝ ↦ f (z + t • d)) ⟪∇ f (z + t • d), d⟫_ℝ t := by
      simpa [Function.comp_def] using
        (hf _ (hseg t ht)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) t t := by
      simpa using (hasDerivAt_pow 2 t).div_const 2
    refine ((hcomp.sub ((hasDerivAt_id t).mul_const ⟪∇ f z, d⟫_ℝ)).sub
      (hsq.mul_const ⟪H d, d⟫_ℝ)).congr_deriv ?_
    simp [inner_sub_left, inner_smul_left]
  have hbound (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
      ‖⟪∇ f (z + t • d) - ∇ f z - H (t • d), d⟫_ℝ‖ ≤ ε * ‖d‖ ^ 2 * (t - 0) ^ 1 := by
    have h := hH _ (hseg t (Set.Ico_subset_Icc_self ht)) z hz
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] at h
    rw [← mul_assoc] at h
    simpa only [sub_zero, pow_one, mul_right_comm (ε : ℝ) t] using
      TauCeti.norm_inner_le_mul_norm_sq_of_norm_le (𝕜 := ℝ) h
  have hmvt := TauCeti.norm_image_sub_le_of_norm_deriv_le_mul_pow_sub_left zero_le_one
    (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) hbound
  have h1 : φ 1 = f y - ⟪∇ f z, d⟫_ℝ - ⟪H d, d⟫_ℝ / 2 := by simp [φ, d]; ring
  have h0 : φ 0 = f z := by simp [φ]
  norm_num only [h1, h0, Real.norm_eq_abs, sub_zero, mul_one] at hmvt
  linarith [(abs_le.1 hmvt).2]
