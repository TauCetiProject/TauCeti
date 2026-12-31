/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# The derivative of a nearest-point projection

An idempotent bounded operator `P` on an inner product space for which `‖x - P x‖ ≤ ‖x‖` for every
`x` is the orthogonal projection onto its range: for `x` orthogonal to the range, the vectors `x`
and `P x` are orthogonal, so `‖x‖² + ‖P x‖² = ‖x - P x‖² ≤ ‖x‖²` and `P x = 0`.

If a map `r` satisfies `‖z - r z‖ ≤ ‖z - y‖` for `z` near a point `y`, as a nearest-point projection
onto a set containing `y` does, then its derivative `D` at `y` satisfies `‖v - D v‖ ≤ ‖v‖`. Hence
an idempotent derivative of such a map is an orthogonal projection.

## Main results

* `IsIdempotentElem.eq_starProjection_of_norm_sub_apply_le`: an idempotent operator with
  `‖x - P x‖ ≤ ‖x‖` is the orthogonal projection onto its range.
* `HasFDerivAt.norm_sub_apply_le_of_eventually_norm_sub_le`: the bound on the derivative.
* `HasFDerivAt.eq_starProjection_of_eventually_norm_sub_le`: an idempotent derivative at `y` of a
  map moving the points `z` near `y` by at most `‖z - y‖` is an orthogonal projection.
-/

public section

open Filter Topology
open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]

/-- An idempotent bounded operator `P` on an inner product space with `‖x - P x‖ ≤ ‖x‖` for every
`x` is the orthogonal projection onto its range. -/
theorem IsIdempotentElem.eq_starProjection_of_norm_sub_apply_le [InnerProductSpace 𝕜 E]
    {P : E →L[𝕜] E} (hP : IsIdempotentElem P) (h : ∀ x, ‖x - P x‖ ≤ ‖x‖)
    [P.range.HasOrthogonalProjection] : P = P.range.starProjection := by
  have hPP : ∀ y, P (P y) = P y := fun y ↦ by
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, hP.eq]
  -- `P` vanishes on the orthogonal complement of its range.
  have hzero : ∀ w ∈ P.rangeᗮ, P w = 0 := fun w hw ↦ by
    have hinner : ⟪w, P w⟫_𝕜 = 0 :=
      Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ w) hw
    have hpyth := norm_sub_sq (𝕜 := 𝕜) w (P w)
    rw [hinner, map_zero, mul_zero, sub_zero] at hpyth
    have hle := pow_le_pow_left₀ (norm_nonneg _) (h w) 2
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (by linarith) (sq_nonneg _)))
  ext x
  obtain ⟨u, hu⟩ : P.range.starProjection x ∈ P.range := Submodule.starProjection_apply_mem _ x
  rw [ContinuousLinearMap.coe_coe] at hu
  have hdiff := hzero _ (P.range.sub_starProjection_mem_orthogonal x)
  rw [map_sub, sub_eq_zero, ← hu, hPP, hu] at hdiff
  exact hdiff

section NormedSpace

variable [NormedSpace 𝕜 E] {r : E → E} {D : E →L[𝕜] E} {y : E}

/-- If `r` moves every point `z` near `y` by at most `‖z - y‖`, then its derivative `D` at `y`
satisfies `‖v - D v‖ ≤ ‖v‖`. -/
theorem HasFDerivAt.norm_sub_apply_le_of_eventually_norm_sub_le (hD : HasFDerivAt r D y)
    (h : ∀ᶠ z in 𝓝 y, ‖z - r z‖ ≤ ‖z - y‖) (v : E) : ‖v - D v‖ ≤ ‖v‖ := by
  have hy : r y = y := by simpa [sub_eq_zero, eq_comm] using h.self_of_nhds
  have hle : ‖ContinuousLinearMap.id 𝕜 E - D‖ ≤ 1 :=
    ((hasFDerivAt_id y).sub hD).le_of_lip' zero_le_one (h.mono fun z hz ↦ by simpa [hy] using hz)
  simpa using (ContinuousLinearMap.id 𝕜 E - D).le_of_opNorm_le hle v

end NormedSpace

/-- **The derivative of a nearest-point projection.** If `r` moves every point `z` near `y` by at
most `‖z - y‖` and its derivative at `y` is idempotent, then the derivative is the orthogonal
projection onto its range. -/
theorem HasFDerivAt.eq_starProjection_of_eventually_norm_sub_le [InnerProductSpace 𝕜 E]
    {r : E → E} {D : E →L[𝕜] E} {y : E} (hD : HasFDerivAt r D y) (hidem : IsIdempotentElem D)
    (h : ∀ᶠ z in 𝓝 y, ‖z - r z‖ ≤ ‖z - y‖) [D.range.HasOrthogonalProjection] :
    D = D.range.starProjection :=
  hidem.eq_starProjection_of_norm_sub_apply_le
    (hD.norm_sub_apply_le_of_eventually_norm_sub_le h)
