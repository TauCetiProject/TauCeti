/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# The real part of an inner product

On a complex inner product space, the real part `Re ⟪x, y⟫` of the inner product is the real inner
product of the underlying real inner product space (`InnerProductSpace.rclikeToReal`). This file
packages it as a continuous real-bilinear map `TauCeti.reInnerCLM`, so the calculus of bounded
bilinear maps applies to `Re ⟪f, g⟫` without installing the real inner product structure as an
instance. It also records `TauCeti.re_inner_smul_eq_real_inner_lsmul`, which rewrites
`Re ⟪c • x, y⟫` as a real inner product against the real-linear map `x ↦ c • x`, and
`TauCeti.re_inner_real_smul_right`, which pulls a real scalar out of `Re ⟪x, t • y⟫`, and
the weighted coercivity lower bound `TauCeti.sub_le_re_inner_smul_add`.

Over `𝕜 = ℝ` or `ℂ`, a real-linear isometry from a real inner product space to an inner product
space over `𝕜` carries the real inner product to the real part of the inner product
(`LinearIsometry.re_inner_map_map`).
-/

public section

open Complex
open scoped InnerProductSpace

/-- **A real-linear isometry preserves the real part of the inner product.** -/
@[simp]
theorem LinearIsometry.re_inner_map_map {𝕜 H K : Type*} [RCLike 𝕜] [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] [SeminormedAddCommGroup K] [InnerProductSpace 𝕜 K] [Module ℝ K]
    (j : H →ₗᵢ[ℝ] K) (x y : H) : RCLike.re ⟪j x, j y⟫_𝕜 = ⟪x, y⟫_ℝ := by
  rw [re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four, ← j.map_add, ← j.map_sub,
    j.norm_map, j.norm_map, ← re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four (𝕜 := ℝ),
    RCLike.re_to_real]

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The real part `Re ⟪x, y⟫` of a complex inner product, as a continuous real-bilinear map. -/
noncomputable def reInnerCLM : E →L[ℝ] E →L[ℝ] ℝ :=
  letI := InnerProductSpace.rclikeToReal ℂ E
  innerSL ℝ

@[simp]
theorem reInnerCLM_apply (x y : E) : reInnerCLM x y = re ⟪x, y⟫_ℂ :=
  (rfl)

/-- For the real inner product `InnerProductSpace.complexToReal`, `Re ⟪c • x, y⟫` is the real inner
product of `y` with the real-linear map `ContinuousLinearMap.lsmul ℝ ℂ c` applied to `x`. -/
theorem re_inner_smul_eq_real_inner_lsmul (c : ℂ) (x y : E) :
    letI := InnerProductSpace.complexToReal (G := E)
    re ⟪c • x, y⟫_ℂ = ⟪y, ContinuousLinearMap.lsmul ℝ ℂ c x⟫_ℝ := by
  rw [ContinuousLinearMap.lsmul_apply, real_inner_eq_re_inner ℂ, ← RCLike.re_to_complex,
    inner_re_symm]

/-- A real scalar on the right of a complex inner product comes out of its real part:
`Re ⟪x, t • y⟫ = t * Re ⟪x, y⟫`. -/
theorem re_inner_real_smul_right (x y : E) (t : ℝ) : re ⟪x, t • y⟫_ℂ = t * re ⟪x, y⟫_ℂ := by
  rw [inner_smul_right_eq_smul, Complex.smul_re, smul_eq_mul]

/-- Weighted coercivity lower bound in a complex inner product space: if `0 ≤ ψ`,
`lam * ‖gu‖ ^ 2 ≤ Re ⟪w, gu⟫`, and `‖w‖ ≤ Lam * ‖gu‖`, then
`lam * ψ * ‖gu‖ ^ 2 - Lam * ‖gu‖ * ‖v‖ ≤ Re ⟪w, (ψ : ℂ) • gu + v⟫` for every `v`. -/
theorem sub_le_re_inner_smul_add {lam Lam ψ : ℝ} (hψ : 0 ≤ ψ) {w gu v : E}
    (hacc : lam * ‖gu‖ ^ 2 ≤ re ⟪w, gu⟫_ℂ) (hw : ‖w‖ ≤ Lam * ‖gu‖) :
    lam * ψ * ‖gu‖ ^ 2 - Lam * ‖gu‖ * ‖v‖ ≤ re ⟪w, (ψ : ℂ) • gu + v⟫_ℂ := by
  rw [inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul]
  have hmain := mul_le_mul_of_nonneg_left hacc hψ
  have hle : ‖⟪w, v⟫_ℂ‖ ≤ Lam * ‖gu‖ * ‖v‖ :=
    (norm_inner_le_norm w v).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg v))
  linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans hle)).1]

end TauCeti
