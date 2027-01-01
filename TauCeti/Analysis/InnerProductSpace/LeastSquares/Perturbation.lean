/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LeastSquares.Basic
import TauCeti.Analysis.InnerProductSpace.RelativeNormBound

/-!
# Perturbations of least squares problems

Compare fits `A x` and `B y` to data `b` and `c`, with residuals `r` and `s`. To control
the change of solution in the metric of `B`, it suffices to control the relative change
of the maps **in the single direction** `y - x`. Neither map has to be injective.

The vector `d = B (y - x)` is orthogonal to `s`. If `a = A (y - x)` and
`‖d - a‖ ≤ δ ‖a‖` with `δ ≤ 1`, a second comparison, now with `(1 - δ²) a`, gives
`‖d - (1 - δ²) a‖ ≤ δ ‖d‖`. Orthogonality to `a` then bounds the component of `r`
along `d`. For `δ ≥ 1` the same component bound follows from Cauchy–Schwarz.
Completing a square yields the residual estimate with no cross term.
-/

public section

open scoped InnerProductSpace
open RCLike

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

private theorem fit_and_residual_bounds {d r s e : F} {t : ℝ}
    (ht : 0 ≤ t) (hd : re ⟪d, r⟫_𝕜 ≤ ‖d‖ * t) (hs : 0 ≤ re ⟪d, s⟫_𝕜)
    (he : r - s = d - e) :
    ‖d‖ ≤ t + ‖e‖ ∧ ‖r - s‖ ^ 2 ≤ t ^ 2 + ‖e‖ ^ 2 := by
  have hi : ‖d‖ ^ 2 - re ⟪d, r⟫_𝕜 ≤ re ⟪d, e⟫_𝕜 := by
    have he' : e = d - (r - s) := by rw [he, sub_sub_cancel]
    simp only [he', inner_sub_right, map_sub, inner_self_eq_norm_sq]
    linarith only [hs]
  constructor
  · have hu := re_inner_le_norm (𝕜 := 𝕜) d e
    by_cases h : d = 0
    · subst d
      rw [norm_zero]
      exact add_nonneg ht (norm_nonneg _)
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h)
    linarith only [hi, hu, hd]
  · rw [he, norm_sub_sq (𝕜 := 𝕜)]
    linarith only [hi, hd, sq_nonneg (‖d‖ - t)]

variable [AddCommGroup E] [Module 𝕜 E]

/-- **Least squares perturbation in the fitted metric.** Set `e = (c - b) - (B x - A x)`.
A relative bound in the direction of the solution change controls both its image under `B`
and the squared change of the residual. -/
theorem IsLeastSquares.norm_apply_sub_le_and_norm_residual_sub_sq_le
    {A B : E →ₗ[𝕜] F} {b c : F} {x y : E} {δ : ℝ}
    (hx : A.IsLeastSquares b x) (hy : B.IsLeastSquares c y)
    (hδ : 0 ≤ δ)
    (h : ‖B (y - x) - A (y - x)‖ ≤ δ * ‖A (y - x)‖) :
    let e := (c - b) - (B x - A x)
    ‖B (y - x)‖ ≤ δ * ‖b - A x‖ + ‖e‖ ∧
      ‖(b - A x) - (c - B y)‖ ^ 2 ≤ (δ * ‖b - A x‖) ^ 2 + ‖e‖ ^ 2 := by
  have hr := Submodule.inner_right_of_mem_orthogonal (mem_range_self A (y - x))
    (isLeastSquares_iff_sub_mem_orthogonal_range.mp hx)
  have hs := Submodule.inner_right_of_mem_orthogonal (mem_range_self B (y - x))
    (isLeastSquares_iff_sub_mem_orthogonal_range.mp hy)
  refine fit_and_residual_bounds (by positivity)
    ((RCLike.re_le_norm _).trans (TauCeti.norm_inner_le_of_norm_sub_le_of_inner_eq_zero h hr))
    (by simp only [hs, map_zero, le_refl]) ?_
  rw [map_sub]
  abel

end LinearMap
