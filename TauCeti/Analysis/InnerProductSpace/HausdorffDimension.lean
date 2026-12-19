/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
import TauCeti.Analysis.InnerProductSpace.OrthonormalSplitting
import TauCeti.Analysis.InnerProductSpace.Projection.OrthogonalVector

/-!
# Hausdorff dimension of affine subspaces cut out by inner products

In a real inner product space `E`, the set of solutions `z` of the equations `⟪z - x, v i⟫ = 0`
for an arbitrary family `v : ι → E` is the translate by `x` of the orthogonal complement of
`span ℝ (range v)`; a zero vector `v i` imposes no constraint. Translation and the inclusion of a
subspace are isometries, so when that orthogonal complement is finite-dimensional, the Hausdorff
dimension of the solution set is its dimension. In a finite-dimensional space, for a linearly
independent family it is `finrank ℝ E - Nat.card ι`.

## Main statements

* `TauCeti.dimH_setOf_forall_inner_sub_eq_zero` — the solution set through `x` with normals `v`
  has Hausdorff dimension `finrank ℝ (span ℝ (range v))ᗮ`;
* `TauCeti.dimH_setOf_forall_inner_sub_eq_zero_of_linearIndependent` — for a linearly independent
  family of normals in a finite-dimensional space, the Hausdorff dimension is
  `finrank ℝ E - Nat.card ι`.
-/

public section

open Module Set
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The set of solutions `z` of the equations `⟪z - x, v i⟫ = 0` has Hausdorff dimension equal to
the dimension of the orthogonal complement of the span of the `v i`, provided that complement is
finite-dimensional. Zero vectors `v i` impose no constraint. -/
theorem dimH_setOf_forall_inner_sub_eq_zero {ι : Type*} (v : ι → E)
    [FiniteDimensional ℝ (Submodule.span ℝ (range v))ᗮ] (x : E) :
    dimH {z : E | ∀ i, ⟪z - x, v i⟫ = 0} =
      (finrank ℝ (Submodule.span ℝ (range v))ᗮ : ℝ≥0∞) := by
  let K : Submodule ℝ E := (Submodule.span ℝ (range v))ᗮ
  let f : K → E := (fun y ↦ y + x) ∘ K.subtypeₗᵢ
  have hf_apply (w : K) : f w = (w : E) + x := by
    simp only [f, Function.comp_apply, Submodule.coe_subtypeₗᵢ, Submodule.subtype_apply]
  have hf : Isometry f := (isometry_add_right x).comp K.subtypeₗᵢ.isometry
  have hrange : {z : E | ∀ i, ⟪z - x, v i⟫ = 0} = range f := by
    ext z
    refine ⟨fun hz ↦ ⟨⟨z - x, Submodule.mem_orthogonal_span_range_iff.2 fun i ↦ ?_⟩, ?_⟩, ?_⟩
    · rw [real_inner_comm]
      exact hz i
    · rw [hf_apply, sub_add_cancel]
    · rintro ⟨w, rfl⟩ i
      rw [hf_apply, add_sub_cancel_right, real_inner_comm]
      exact Submodule.mem_orthogonal_span_range_iff.1 w.property i
  rw [hrange, ← image_univ, hf.dimH_image, Real.dimH_univ_eq_finrank]

/-- In a finite-dimensional space, the set of solutions `z` of the equations `⟪z - x, v i⟫ = 0`
for a linearly independent family `v` has Hausdorff dimension `finrank ℝ E - Nat.card ι`. -/
theorem dimH_setOf_forall_inner_sub_eq_zero_of_linearIndependent [FiniteDimensional ℝ E]
    {ι : Type*} {v : ι → E} (hv : LinearIndependent ℝ v) (x : E) :
    dimH {z : E | ∀ i, ⟪z - x, v i⟫ = 0} = ((finrank ℝ E - Nat.card ι : ℕ) : ℝ≥0∞) := by
  have : Fintype ι := @Fintype.ofFinite ι hv.finite
  rw [dimH_setOf_forall_inner_sub_eq_zero, hv.finrank_orthogonal_span, Nat.card_eq_fintype_card]

end TauCeti
