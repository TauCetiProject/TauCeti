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

The exterior products of two orthonormal frames are unit vectors. The overlap of the exterior
product of an orthonormal frame with that of any family is bounded by the product of the norms of
the projections of the family onto the span of the frame. For two orthonormal frames it is
bounded by the norm of the projection of each vector of one frame onto the span of the other. It
controls both the directed projection gap and the operator-norm difference of the projections.
-/

public noncomputable section

open Set exteriorPower
open scoped InnerProductSpace

namespace Orthonormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ}

/-- The absolute overlap of the exterior products of an orthonormal frame `u` and of any family `v`
is bounded by the product of the norms of the projections of the `v i` onto the span of `u`. -/
theorem abs_inner_ιMulti_le_prod_norm_starProjection {u : Fin k → E} (hu : Orthonormal ℝ u)
    (v : Fin k → E) :
    |⟪ιMulti ℝ k u, ιMulti ℝ k v⟫_ℝ| ≤
      ∏ i, ‖(Submodule.span ℝ (range u)).starProjection (v i)‖ := by
  let U := Submodule.span ℝ (range u)
  have heq : ⟪ιMulti ℝ k u, ιMulti ℝ k v⟫_ℝ =
      ⟪ιMulti ℝ k u, ιMulti ℝ k (fun i ↦ U.starProjection (v i))⟫_ℝ := by
    rw [inner_ιMulti_ιMulti, inner_ιMulti_ιMulti]
    congr 1
    ext i l
    simp only [Matrix.of_apply]
    rw [← U.inner_starProjection_left_eq_right,
      U.starProjection_eq_self_iff.mpr (Submodule.subset_span (mem_range_self l))]
  rw [heq]
  calc
    _ ≤ ‖ιMulti ℝ k u‖ * ‖ιMulti ℝ k (fun i ↦ U.starProjection (v i))‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ ∏ i, ‖U.starProjection (v i)‖ := by
      rw [hu.norm_ιMulti, one_mul]
      exact norm_ιMulti_le_prod_norm _

/-- The absolute overlap of the exterior products of an orthonormal frame `u` and of a family `v`
is bounded by the norm of the projection of `v j` onto the span of `u`, if the other vectors of `v`
have norm at most one. -/
theorem abs_inner_ιMulti_le_norm_starProjection {u v : Fin k → E} (hu : Orthonormal ℝ u)
    {j : Fin k} (hv : ∀ i ≠ j, ‖v i‖ ≤ 1) :
    |⟪ιMulti ℝ k u, ιMulti ℝ k v⟫_ℝ| ≤ ‖(Submodule.span ℝ (range u)).starProjection (v j)‖ := by
  refine (hu.abs_inner_ιMulti_le_prod_norm_starProjection v).trans ?_
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
    fun i hi ↦ (Submodule.norm_starProjection_apply_le _ _).trans
      (hv i (Finset.ne_of_mem_erase hi)))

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
        (hu.abs_inner_ιMulti_le_norm_starProjection (j := j) fun i _ ↦ (hv.1 i).le) 2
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
