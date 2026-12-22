/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
public import TauCeti.Analysis.InnerProductSpace.Projection.Gap.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.FrobeniusSine

/-!
# Orthogonal projection gaps and exterior products

The exterior products of two orthonormal frames are unit vectors. Their overlap is bounded by
the norm of the projection of each vector of one frame onto the span of the other frame. It
controls both the directed projection gap and the operator-norm difference of the projections.
-/

public noncomputable section

open Set exteriorPower
open scoped InnerProductSpace

namespace Orthonormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ}

/-- The absolute overlap of the exterior products of two orthonormal frames is bounded by the
norm of the projection of any vector of the second frame onto the span of the first frame. -/
theorem abs_inner_ιMulti_le_norm_starProjection {u v : Fin k → E} (hu : Orthonormal ℝ u)
    (hv : Orthonormal ℝ v) (j : Fin k) :
    |⟪ιMulti ℝ k u, ιMulti ℝ k v⟫_ℝ| ≤ ‖(Submodule.span ℝ (range u)).starProjection (v j)‖ := by
  let U := Submodule.span ℝ (range u)
  have heq : ⟪ιMulti ℝ k u, ιMulti ℝ k v⟫_ℝ =
      ⟪ιMulti ℝ k u, ιMulti ℝ k (fun i ↦ U.starProjection (v i))⟫_ℝ := by
    rw [inner_ιMulti_ιMulti, inner_ιMulti_ιMulti]
    congr 1
    ext i l
    simp only [Matrix.of_apply]
    rw [← U.inner_starProjection_left_eq_right,
      U.starProjection_eq_self_iff.mpr (Submodule.subset_span (mem_range_self l))]
  have hnorm (i : Fin k) : ‖U.starProjection (v i)‖ ≤ 1 :=
    (U.norm_starProjection_apply_le _).trans_eq (hv.1 i)
  rw [heq]
  calc
    _ ≤ ‖ιMulti ℝ k u‖ * ‖ιMulti ℝ k (fun i ↦ U.starProjection (v i))‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ ∏ i, ‖U.starProjection (v i)‖ := by
      rw [hu.norm_ιMulti, one_mul]
      exact norm_ιMulti_le_prod_norm _
    _ ≤ ‖U.starProjection (v j)‖ := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hnorm i)

/-- The squared directed gap from the second frame span to the first is bounded by the frame
dimension times one minus the squared overlap of their exterior products. -/
theorem sq_directedProjectionGap_span_range_le {u v : Fin k → E} (hu : Orthonormal ℝ u)
    (hv : Orthonormal ℝ v) :
    ((Submodule.span ℝ (range v)).directedProjectionGap (Submodule.span ℝ (range u))) ^ 2 ≤
      k * (1 - ⟪ιMulti ℝ k u, ιMulti ℝ k v⟫_ℝ ^ 2) := by
  let U := Submodule.span ℝ (range u)
  let V := Submodule.span ℝ (range v)
  calc
    _ ≤ (V.sinThetaFrobenius U) ^ 2 :=
      pow_le_pow_left₀ (V.directedProjectionGap_nonneg U)
        (V.directedProjectionGap_le_sinThetaFrobenius U) 2
    _ = ∑ j, ‖Uᗮ.starProjection (v j)‖ ^ 2 :=
      V.sq_sinThetaFrobenius_eq_sum_projection_of_orthonormal U hv rfl
    _ ≤ ∑ _j : Fin k, (1 - ⟪ιMulti ℝ k u, ιMulti ℝ k v⟫_ℝ ^ 2) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h := pow_le_pow_left₀ (abs_nonneg _)
        (hu.abs_inner_ιMulti_le_norm_starProjection hv j) 2
      rw [sq_abs] at h
      have hh := U.norm_sq_eq_add_norm_sq_starProjection (v j)
      rw [hv.1, one_pow] at hh
      linarith
    _ = _ := by simp [mul_sub]

/-- The squared operator norm of the difference of the frame projections is bounded by the
frame dimension times one minus the squared overlap of their exterior products. -/
theorem norm_starProjection_span_range_sub_sq_le {u v : Fin k → E}
    (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) :
    ‖(Submodule.span ℝ (range v)).starProjection -
        (Submodule.span ℝ (range u)).starProjection‖ ^ 2 ≤
      k * (1 - ⟪ιMulti ℝ k u, ιMulti ℝ k v⟫_ℝ ^ 2) := by
  rw [← Submodule.projectionGap_def, Submodule.projectionGap_eq_max]
  obtain ⟨h, _⟩ | ⟨h, _⟩ := max_cases
    ((Submodule.span ℝ (range v)).directedProjectionGap (Submodule.span ℝ (range u)))
    ((Submodule.span ℝ (range u)).directedProjectionGap (Submodule.span ℝ (range v)))
  · rw [h]
    exact hu.sq_directedProjectionGap_span_range_le hv
  · rw [h, real_inner_comm]
    exact hv.sq_directedProjectionGap_span_range_le hu


end Orthonormal
