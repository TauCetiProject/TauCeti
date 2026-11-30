/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import TauCeti.Analysis.InnerProductSpace.OrthonormalSplitting
import TauCeti.Analysis.InnerProductSpace.Projection.Basic

/-!
# Hausdorff dimension of affine subspaces cut out by inner products

In a finite-dimensional real inner product space `E`, the affine subspace through `x` cut out by
the equations `⟪z - x, v i⟫ = 0` for an arbitrary family `v : ι → E` is the translate by `x` of
the orthogonal complement of `span ℝ (range v)`. Translation and the inclusion of a subspace are
isometries, so the Hausdorff dimension of this affine subspace is the dimension of that
orthogonal complement. For a finite linearly independent family it is `finrank ℝ E - card ι`.

## Main statements

* `TauCeti.dimH_setOf_forall_inner_sub_eq_zero` — the affine subspace through `x` with normals
  `v` has Hausdorff dimension `finrank ℝ (span ℝ (range v))ᗮ`;
* `TauCeti.dimH_setOf_forall_inner_sub_eq_zero_of_linearIndependent` — for a finite linearly
  independent family of normals, the Hausdorff dimension is `finrank ℝ E - Fintype.card ι`.
-/

public section

open Module Set
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The intersection of the affine hyperplanes through `x` with normals `v i` has Hausdorff
dimension equal to the dimension of the orthogonal complement of the span of the normals. -/
theorem dimH_setOf_forall_inner_sub_eq_zero {ι : Type*} (v : ι → E) (x : E) :
    dimH {z : E | ∀ i, ⟪z - x, v i⟫ = 0} =
      (finrank ℝ (Submodule.span ℝ (range v))ᗮ : ℝ≥0∞) := by
  let K : Submodule ℝ E := (Submodule.span ℝ (range v))ᗮ
  let f (z : K) : E := (z : E) + x
  have hf : Isometry f := (isometry_add_right x).comp K.subtypeₗᵢ.isometry
  have hrange : {z : E | ∀ i, ⟪z - x, v i⟫ = 0} = range f := by
    ext z
    refine ⟨fun hz ↦ ⟨⟨z - x, Submodule.mem_orthogonal_span_range_iff.2 fun i ↦ ?_⟩,
      sub_add_cancel z x⟩, ?_⟩
    · rw [real_inner_comm]
      exact hz i
    · rintro ⟨w, rfl⟩ i
      have hw := Submodule.mem_orthogonal_span_range_iff.1 w.property i
      rwa [add_sub_cancel_right, real_inner_comm]
  rw [hrange, ← image_univ, hf.dimH_image, Real.dimH_univ_eq_finrank]

/-- The intersection of the affine hyperplanes through `x` whose normals form a finite linearly
independent family `v` has Hausdorff dimension `finrank ℝ E - Fintype.card ι`. -/
theorem dimH_setOf_forall_inner_sub_eq_zero_of_linearIndependent {ι : Type*} [Fintype ι]
    {v : ι → E} (hv : LinearIndependent ℝ v) (x : E) :
    dimH {z : E | ∀ i, ⟪z - x, v i⟫ = 0} = ((finrank ℝ E - Fintype.card ι : ℕ) : ℝ≥0∞) := by
  rw [dimH_setOf_forall_inner_sub_eq_zero, hv.finrank_orthogonal_span]

end TauCeti
