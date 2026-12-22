/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton

/-!
# Norm bounds for the projection onto the hyperplane orthogonal to a unit vector

Let `e` be a unit vector and `P` the orthogonal projection onto `(𝕜 ∙ e)ᗮ`. A vector `w`
orthogonal to a unit vector `u` close to `e` is almost orthogonal to `e`, so it is controlled by
its projection: `‖w‖ ≤ 2 ‖P w‖` when `‖u - e‖ ≤ 1/2`. Conversely, a nonzero real vector `v` whose
direction `v / ‖v‖` is close to `e` has a small projection: `‖P v‖ ≤ ‖v‖ ‖v / ‖v‖ - e‖`.

## Main results

* `Submodule.norm_le_two_mul_norm_orthogonalProjectionOnto_orthogonalComplement_singleton`:
  `‖w‖ ≤ 2 ‖P w‖` for `w` orthogonal to a unit vector `u` with `‖u - e‖ ≤ 1/2`.
* `Submodule.norm_orthogonalProjectionOnto_orthogonalComplement_singleton_le`:
  `‖P v‖ ≤ ‖v‖ ‖v / ‖v‖ - e‖` in a real inner product space.
-/

public section

open scoped InnerProductSpace

namespace Submodule

section RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A vector orthogonal to a vector `u` within `1/2` of the unit vector `e` is at most twice its
projection onto the orthogonal complement of `e`. -/
theorem norm_le_two_mul_norm_orthogonalProjectionOnto_orthogonalComplement_singleton
    {u e w : E} (he : ‖e‖ = 1) (hue : ‖u - e‖ ≤ 2⁻¹) (huw : ⟪u, w⟫_𝕜 = 0) :
    ‖w‖ ≤ 2 * ‖(𝕜 ∙ e)ᗮ.orthogonalProjectionOnto w‖ := by
  have h1 : ‖⟪e, w⟫_𝕜 • e‖ ≤ 2⁻¹ * ‖w‖ := by
    have : ⟪e, w⟫_𝕜 = -⟪u - e, w⟫_𝕜 := by rw [inner_sub_left, huw]; ring
    rw [norm_smul, he, mul_one, this, norm_neg]
    exact (norm_inner_le_norm _ _).trans (by gcongr)
  have h2 : ‖w‖ ≤ ‖⟪e, w⟫_𝕜 • e‖ + ‖(𝕜 ∙ e)ᗮ.orthogonalProjectionOnto w‖ := by
    conv_lhs => rw [← TauCeti.inner_smul_add_starProjection_eq 𝕜 he w]
    exact (norm_add_le _ _).trans_eq (by rw [starProjection_apply, norm_coe])
  linarith

end RCLike

section Real

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The projection of `v` onto the orthogonal complement of `e` is at most `‖v‖ ‖v / ‖v‖ - e‖`. -/
theorem norm_orthogonalProjectionOnto_orthogonalComplement_singleton_le (v e : F) :
    ‖(ℝ ∙ e)ᗮ.orthogonalProjectionOnto v‖ ≤ ‖v‖ * ‖‖v‖⁻¹ • v - e‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv' : v = ‖v‖ • (‖v‖⁻¹ • v - e) + ‖v‖ • e := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul,
      sub_add_cancel]
  conv_lhs => rw [hv']
  rw [map_add, map_smul, map_smul, orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero,
    smul_zero, add_zero, norm_smul, norm_norm]
  gcongr
  exact (ℝ ∙ e)ᗮ.norm_orthogonalProjectionOnto_apply_le _

end Real

end Submodule
