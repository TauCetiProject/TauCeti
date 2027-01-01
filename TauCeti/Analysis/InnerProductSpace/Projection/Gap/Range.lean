/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.Gap.Basic
import TauCeti.Analysis.Normed.Operator.LowerBound

/-!
# The gap between the ranges of a map and of its perturbation

Let `T : E →ₗ[𝕜] F` be bounded below, `σ ‖v‖ ≤ ‖T v‖` with `σ > 0`, and let `S` be a
perturbation of `T` with `‖S v - T v‖ ≤ δ ‖v‖` and `δ ≥ 0`. The directed gap from the range of
`T` to that of `S` is at most `δ / σ`, because a vector `T w` of the first range differs from the
vector `S w` of the second by at most `δ ‖w‖ ≤ δ / σ ‖T w‖`. When `E` is finite-dimensional and
`δ < σ`, both maps are injective, so their ranges have the same dimension, the two directed gaps
coincide, and the gap `‖P_{range T} - P_{range S}‖` is at most `δ / σ` as well. For `δ ≥ σ` this
holds because the gap is at most `1`.

## Main results

* `LinearMap.directedProjectionGap_range_le`: the directed gap from the range of `T` to the
  range of its perturbation `S` is at most `δ / σ`.
* `LinearMap.projectionGap_range_le`: the gap between the ranges of `T` and of its perturbation
  `S` is at most `δ / σ`.
-/

public section

open Submodule

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [Module 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] {T S : E →ₗ[𝕜] F} {σ δ : ℝ}

/-- **The directed gap between the ranges of a map and of its perturbation.** If
`σ ‖v‖ ≤ ‖T v‖` with `σ > 0` and `‖S v - T v‖ ≤ δ ‖v‖` with `δ ≥ 0`, then every vector of the
range of `T` has its component orthogonal to the range of `S` bounded by `δ / σ` times its
norm. -/
theorem directedProjectionGap_range_le [(range T).HasOrthogonalProjection]
    [(range S).HasOrthogonalProjection] (hσ : 0 < σ) (hδ : 0 ≤ δ)
    (hT : ∀ v, σ * ‖v‖ ≤ ‖T v‖) (hST : ∀ v, ‖S v - T v‖ ≤ δ * ‖v‖) :
    directedProjectionGap (range T) (range S) ≤ δ / σ := by
  refine (directedProjectionGap_le_iff _ _ (div_nonneg hδ hσ.le)).2 ?_
  rintro _ ⟨w, rfl⟩
  -- `T w = S w - (S w - T w)`, and `S w` lies in the range of `S`.
  have hw : (range S)ᗮ.starProjection (T w) = -(range S)ᗮ.starProjection (S w - T w) := by
    rw [map_sub, starProjection_orthogonal_apply_eq_zero (mem_range_self S w), zero_sub, neg_neg]
  rw [hw, norm_neg]
  calc ‖(range S)ᗮ.starProjection (S w - T w)‖ ≤ ‖S w - T w‖ :=
        (range S)ᗮ.norm_starProjection_apply_le _
    _ ≤ δ * ‖w‖ := hST w
    _ ≤ δ / σ * ‖T w‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hσ, mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith [hT w]) hδ

variable [FiniteDimensional 𝕜 E]

/-- **The gap between the ranges of a map and of its perturbation.** If `σ ‖v‖ ≤ ‖T v‖` with
`σ > 0` and `‖S v - T v‖ ≤ δ ‖v‖` with `δ ≥ 0`, then `‖P_{range T} - P_{range S}‖ ≤ δ / σ`. For
`δ < σ` both ranges have the dimension of `E`, so the gap is the directed gap from the range of
`T`; for `δ ≥ σ` the bound holds because the gap is at most `1`. -/
theorem projectionGap_range_le (hσ : 0 < σ) (hδ : 0 ≤ δ) (hT : ∀ v, σ * ‖v‖ ≤ ‖T v‖)
    (hST : ∀ v, ‖S v - T v‖ ≤ δ * ‖v‖) : projectionGap (range T) (range S) ≤ δ / σ := by
  rcases lt_or_ge δ σ with hδσ | hσδ
  · have hTi := TauCeti.injective_of_forall_mul_norm_le hσ hT
    have hSi := TauCeti.injective_of_forall_mul_norm_le (sub_pos.2 hδσ)
      (TauCeti.sub_mul_norm_le_norm_apply hT hST)
    rw [projectionGap_eq_directedProjectionGap_of_finrank_eq _ _
      ((finrank_range_of_inj hTi).trans (finrank_range_of_inj hSi).symm)]
    exact directedProjectionGap_range_le hσ hδ hT hST
  · exact (projectionGap_le_one _ _).trans ((one_le_div₀ hσ).2 hσδ)

end LinearMap
