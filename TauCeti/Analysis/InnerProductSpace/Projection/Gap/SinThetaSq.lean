/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Overlap
public import TauCeti.Analysis.Normed.Module.Submodule.DistanceGap
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Analysis.InnerProductSpace.Projection.Gap.Distance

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

* `Orthonormal.gap_span_range_sq_le_sinThetaSq`: `gap(U, V)² ≤ sin²_F Θ`.
* `Orthonormal.sinThetaSq_le_card_mul_gap_sq`: `sin²_F Θ ≤ card ι · gap(U, V)²`.
-/

public section

open Metric Module Set Submodule TauCeti
open scoped InnerProductSpace

namespace Orthonormal

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]
  {u v : ι → E}

/-- The squared Frobenius sine is the total squared distance of the second family from the span of
the first. -/
theorem sinThetaSq_eq_sum_infDist_sq (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v) :
    sinThetaSq hu hv = ∑ j, infDist (v j) (span 𝕜 (range u)) ^ 2 := by
  have := FiniteDimensional.span_of_finite 𝕜 (finite_range u)
  simp_rw [sinThetaSq_eq_sum_norm_starProjection_orthogonal_sq hu hv rfl,
    norm_starProjection_eq_infDist, orthogonal_orthogonal]

/-- **The gap is at most the Frobenius sine**: the squared gap between the spans of two orthonormal
families with the same finite index type is at most `sin²_F Θ`. -/
theorem gap_span_range_sq_le_sinThetaSq (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v) :
    gap (span 𝕜 (range u)) (span 𝕜 (range v)) ^ 2 ≤ sinThetaSq hu hv := by
  have := FiniteDimensional.span_of_finite 𝕜 (finite_range u)
  have := FiniteDimensional.span_of_finite 𝕜 (finite_range v)
  have hcard : finrank 𝕜 (span 𝕜 (range v)) = Fintype.card ι :=
    finrank_span_eq_card hv.linearIndependent
  -- The spans have equal dimension, so the gap is the norm of `P_{Uᗮ}` restricted to `V`.
  rw [gap_comm, gap_eq_projectionGap, projectionGap_eq_directedProjectionGap_of_finrank_eq _ _
      (hcard.trans (finrank_span_eq_card hu.linearIndependent).symm), directedProjectionGap_def,
    norm_comp_starProjection_eq_norm_comp_subtypeL,
    sinThetaSq_eq_sum_norm_starProjection_orthogonal_sq hu hv rfl]
  obtain ⟨b, hb⟩ := (orthonormal_span hv).exists_orthonormalBasis_coe_eq hcard
  simpa [hb] using ((span 𝕜 (range u))ᗮ.starProjection ∘L
    (span 𝕜 (range v)).subtypeL).opNorm_sq_le_sum_norm_apply_sq_orthonormalBasis b

/-- **The Frobenius sine is controlled by the gap**: `sin²_F Θ` is at most the number of vectors
times the squared gap between the spans. -/
theorem sinThetaSq_le_card_mul_gap_sq (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v) :
    sinThetaSq hu hv ≤
      Fintype.card ι * gap (span 𝕜 (range u)) (span 𝕜 (range v)) ^ 2 := by
  rw [hu.sinThetaSq_eq_sum_infDist_sq hv, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ pow_le_pow_left₀ infDist_nonneg ?_ 2
  rw [gap_comm]
  exact (infDist_le_directedGap (subset_span (mem_range_self j)) (hv.1 j)).trans
    (directedGap_le_gap _ _)

end Orthonormal
