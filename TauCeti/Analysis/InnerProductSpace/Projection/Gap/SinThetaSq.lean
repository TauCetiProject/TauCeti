/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Overlap
public import TauCeti.Analysis.Normed.Module.Submodule.DistanceGap

/-!
# The gap and the squared Frobenius sine of two orthonormal families

Let `u` and `v` be finite orthonormal families with the same index type `ι`, with spans `U` and
`V`, in an inner product space of any dimension. The squared Frobenius sine
`sin²_F Θ = card ι - ∑ⱼ ∑ᵢ ‖⟪uᵢ, vⱼ⟫‖²` (`TauCeti.sinThetaSq`) is computed from the inner products
of the two families, and the gap `max (δ(U, V)) (δ(V, U))` (`Submodule.gap`) is a supremum of
distances. They are equivalent:

`gap(U, V)² ≤ sin²_F Θ ≤ card ι · gap(U, V)²`.

So the convergence of the spans of finitely many orthonormal vectors, in the sense of the gap, can
be read off from the inner products.

## Main results

* `TauCeti.gap_span_range_sq_le_sinThetaSq`: `gap(U, V)² ≤ sin²_F Θ`.
* `TauCeti.sinThetaSq_le_card_mul_gap_sq`: `sin²_F Θ ≤ card ι · gap(U, V)²`.
-/

public section

open Metric Set Submodule
open scoped InnerProductSpace

namespace TauCeti

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]
  {u v : ι → E}

/-- The squared Frobenius sine is the total squared distance of the second family from the span of
the first. -/
theorem sinThetaSq_eq_sum_infDist_sq (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v) :
    sinThetaSq hu hv = ∑ j, infDist (v j) (span 𝕜 (range u)) ^ 2 := by
  have := FiniteDimensional.span_of_finite 𝕜 (finite_range u)
  simp_rw [sinThetaSq_eq_sum_norm_starProjection_orthogonal_sq hu hv rfl,
    norm_starProjection_eq_infDist, orthogonal_orthogonal]

/-- The directed gap from the span of the second family to the span of the first is at most the
Frobenius sine. -/
private theorem directedGap_span_range_sq_le_sinThetaSq (hu : Orthonormal 𝕜 u)
    (hv : Orthonormal 𝕜 v) :
    directedGap (span 𝕜 (range v)) (span 𝕜 (range u)) ^ 2 ≤ sinThetaSq hu hv := by
  have := FiniteDimensional.span_of_finite 𝕜 (finite_range u)
  refine (Real.le_sqrt (directedGap_nonneg _ _) (sinThetaSq_nonneg hu hv)).1
    (directedGap_le (Real.sqrt_nonneg _) fun x hx hx₁ ↦ ?_)
  -- Expand `x = ∑ cⱼ vⱼ` with `∑ ‖cⱼ‖² ≤ 1` and use the Cauchy–Schwarz inequality.
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun 𝕜).1 hx
  have hc : ∑ j, ‖c j‖ ^ 2 ≤ 1 := by
    simpa [hv.inner_right_fintype, hx₁] using
      hv.sum_inner_products_le (s := Finset.univ) (∑ j, c j • v j)
  rw [← orthogonal_orthogonal (span 𝕜 (range u)), ← norm_starProjection_eq_infDist,
    sinThetaSq_eq_sum_norm_starProjection_orthogonal_sq hu hv rfl, map_sum]
  set Q := (span 𝕜 (range u))ᗮ.starProjection
  calc ‖∑ j, Q (c j • v j)‖ ≤ ∑ j, ‖c j‖ * ‖Q (v j)‖ :=
        norm_sum_le_of_le _ fun j _ ↦ by rw [map_smul, norm_smul]
    _ ≤ √(∑ j, ‖c j‖ ^ 2) * √(∑ j, ‖Q (v j)‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ √(∑ j, ‖Q (v j)‖ ^ 2) :=
        mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 hc)

/-- **The gap is at most the Frobenius sine**: the squared gap between the spans of two orthonormal
families with the same finite index type is at most `sin²_F Θ`. -/
theorem gap_span_range_sq_le_sinThetaSq (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v) :
    gap (span 𝕜 (range u)) (span 𝕜 (range v)) ^ 2 ≤ sinThetaSq hu hv := by
  rcases max_choice (directedGap (span 𝕜 (range u)) (span 𝕜 (range v)))
    (directedGap (span 𝕜 (range v)) (span 𝕜 (range u))) with h | h <;> rw [gap_def, h]
  · rw [sinThetaSq_comm]
    exact directedGap_span_range_sq_le_sinThetaSq hv hu
  · exact directedGap_span_range_sq_le_sinThetaSq hu hv

/-- **The Frobenius sine is controlled by the gap**: `sin²_F Θ` is at most the number of vectors
times the squared gap between the spans. -/
theorem sinThetaSq_le_card_mul_gap_sq (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v) :
    sinThetaSq hu hv ≤
      Fintype.card ι * gap (span 𝕜 (range u)) (span 𝕜 (range v)) ^ 2 := by
  rw [sinThetaSq_eq_sum_infDist_sq, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ pow_le_pow_left₀ infDist_nonneg ?_ 2
  rw [gap_comm]
  exact (infDist_le_directedGap (subset_span (mem_range_self j)) (hv.1 j)).trans
    (directedGap_le_gap _ _)

end TauCeti
