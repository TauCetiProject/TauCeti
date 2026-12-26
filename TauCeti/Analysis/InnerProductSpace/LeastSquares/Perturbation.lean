/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LeastSquares.Basic

/-!
# Perturbations of least squares problems

Compare fits `A x` and `B y` to data `b` and `c`, with residuals `r` and `s`. To control
the change of solution in the metric of `B`, it suffices to control the relative change
of the maps **in the single direction** `y - x`. Neither map has to be injective.

The vector `d = B (y - x)` is orthogonal to `s`. If `a = A (y - x)` and
`‖d - a‖ ≤ δ ‖a‖` with `δ ≤ 1`, a second comparison, now with `(1 - δ²) a`, gives
`‖d - (1 - δ²) a‖ ≤ δ ‖d‖`. Orthogonality to `a` then bounds the component of `r`
along `d`. Completing a square yields the residual estimate with no cross term.
-/

public section

open scoped InnerProductSpace
open RCLike

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

private theorem norm_sub_rescaled_le {a d : F} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : δ ≤ 1)
    (h : ‖d - a‖ ≤ δ * ‖a‖) :
    ‖d - ((1 - δ ^ 2 : ℝ) : 𝕜) • a‖ ≤ δ * ‖d‖ := by
  have hc : 0 ≤ 1 - δ ^ 2 := by nlinarith
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_sub_sq (𝕜 := 𝕜)] at hs
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp
  rw [norm_sub_sq (𝕜 := 𝕜), inner_smul_right, RCLike.mul_re, ofReal_re, ofReal_im,
    zero_mul, sub_zero, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hc]
  linarith only [mul_le_mul_of_nonneg_left hs hc]

private theorem re_inner_le_of_relative {a d r : F} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : δ ≤ 1)
    (h : ‖d - a‖ ≤ δ * ‖a‖) (hr : ⟪a, r⟫_𝕜 = 0) :
    re ⟪d, r⟫_𝕜 ≤ ‖d‖ * (δ * ‖r‖) := by
  have he := re_inner_le_norm (𝕜 := 𝕜) (d - ((1 - δ ^ 2 : ℝ) : 𝕜) • a) r
  rw [inner_sub_left, inner_smul_left, hr, mul_zero, sub_zero] at he
  exact he.trans ((mul_le_mul_of_nonneg_right (norm_sub_rescaled_le hδ h₁ h)
    (norm_nonneg r)).trans_eq (by ring))

private theorem fit_and_residual_bounds {d r s e : F} {t : ℝ}
    (ht : 0 ≤ t) (hd : re ⟪d, r⟫_𝕜 ≤ ‖d‖ * t) (hs : ⟪d, s⟫_𝕜 = 0) (he : r - s = d - e) :
    ‖d‖ ≤ t + ‖e‖ ∧ ‖r - s‖ ^ 2 ≤ t ^ 2 + ‖e‖ ^ 2 := by
  have hi : re ⟪d, e⟫_𝕜 = ‖d‖ ^ 2 - re ⟪d, r⟫_𝕜 := by
    have he' : e = d - (r - s) := by rw [he, sub_sub_cancel]
    rw [he', inner_sub_right, inner_sub_right, hs, sub_zero, map_sub, inner_self_eq_norm_sq]
  constructor
  · have hu := re_inner_le_norm (𝕜 := 𝕜) d e
    rw [hi] at hu
    by_cases h : d = 0
    · subst d
      rw [norm_zero]
      exact add_nonneg ht (norm_nonneg _)
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h)
    linarith
  · rw [he, norm_sub_sq (𝕜 := 𝕜), hi]
    linarith only [hd, sq_nonneg (‖d‖ - t)]

variable [AddCommGroup E] [Module 𝕜 E]

/-- **Least squares perturbation in the fitted metric.** Set `e = (c - b) - (B x - A x)`.
A relative bound in the direction of the solution change controls both its image under `B`
and the squared change of the residual. -/
theorem IsLeastSquares.perturbation {A B : E →ₗ[𝕜] F} {b c : F} {x y : E} {δ : ℝ}
    (hx : A.IsLeastSquares b x) (hy : B.IsLeastSquares c y)
    (hδ : 0 ≤ δ) (h₁ : δ ≤ 1)
    (h : ‖B (y - x) - A (y - x)‖ ≤ δ * ‖A (y - x)‖) :
    let e := (c - b) - (B x - A x)
    ‖B (y - x)‖ ≤ δ * ‖b - A x‖ + ‖e‖ ∧
      ‖(b - A x) - (c - B y)‖ ^ 2 ≤ (δ * ‖b - A x‖) ^ 2 + ‖e‖ ^ 2 := by
  have hr := (Submodule.mem_orthogonal _ _).mp
    (isLeastSquares_iff_sub_mem_orthogonal_range.mp hx) _ (mem_range_self A (y - x))
  have hs := (Submodule.mem_orthogonal _ _).mp
    (isLeastSquares_iff_sub_mem_orthogonal_range.mp hy) _ (mem_range_self B (y - x))
  refine fit_and_residual_bounds (by positivity) (re_inner_le_of_relative hδ h₁ h hr) hs ?_
  rw [map_sub]
  abel

end LinearMap
