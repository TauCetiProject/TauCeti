/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Prod

/-!
# Relative interiors and closures of the fibers of a convex set

Let `D ⊆ E × F` be convex and finite-dimensional, and let `x` be a relative interior point of the
projection of `D` to `E`. Then the relative interior of `D` and the closure of `D` can be computed
fiber by fiber over `x`:

* `Convex.preimage_prodMk_intrinsicInterior`: the fiber of the relative interior is the relative
  interior of the fiber;
* `Convex.preimage_prodMk_closure`: the fiber of the closure is the closure of the fiber.

Both fail over a relative boundary point `x` of the projection. For the triangle
`D = {(x, y) | 0 ≤ y ≤ x ≤ 1}` the fiber over `0` is a point, which is its own relative interior
but lies outside the relative interior of `D`. After the origin is removed from `D`, the fiber over
`0` is empty, while the fiber of the closure is not.

These facts pass from a statement about almost every point of a fiber to a statement about points
of the convex set itself, since the relative boundary of the fiber is a null set.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Theorem 6.8.
-/

public section

open Set

namespace Convex

section TopologicalVectorSpace

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [T2Space F] {D : Set (E × F)}
  [FiniteDimensional ℝ (vectorSpan ℝ D)] {x : E}

/-- Over a relative interior point of the projection, a convex set has a relative interior point. -/
private theorem exists_mk_mem_intrinsicInterior (hD : Convex ℝ D)
    (hx : x ∈ intrinsicInterior ℝ (Prod.fst '' D)) : ∃ y, (x, y) ∈ intrinsicInterior ℝ D := by
  rw [← LinearMap.coe_fst (R := ℝ), LinearMap.intrinsicInterior_image _ hD] at hx
  obtain ⟨⟨_, y⟩, hy, rfl⟩ := hx
  exact ⟨y, hy⟩

/-- **Relative interiors of fibers** (Rockafellar, *Convex Analysis*, Theorem 6.8). Over a relative
interior point `x` of the projection of a convex set `D ⊆ E × F`, the fiber of the relative
interior of `D` is the relative interior of the fiber of `D`. -/
theorem preimage_prodMk_intrinsicInterior (hD : Convex ℝ D)
    (hx : x ∈ intrinsicInterior ℝ (Prod.fst '' D)) :
    Prod.mk x ⁻¹' intrinsicInterior ℝ D = intrinsicInterior ℝ (Prod.mk x ⁻¹' D) := by
  ext y
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · -- Near `y`, the affine span of the fiber lies in the fiber of the affine span.
    have hyD : (x, y) ∈ D := intrinsicInterior_subset hy
    let L : F →ᵃ[ℝ] E × F := (AffineMap.const ℝ F x).prod (AffineMap.id ℝ F)
    have hL : affineSpan ℝ (Prod.mk x ⁻¹' D) ≤ (affineSpan ℝ D).comap L :=
      affineSpan_le.2 fun z hz ↦ subset_affineSpan ℝ D hz
    refine TauCeti.mem_intrinsicInterior_iff_eventually.2 ⟨subset_affineSpan ℝ _ hyD, ?_⟩
    filter_upwards [(Continuous.prodMk_right x).continuousAt.eventually
      (TauCeti.mem_intrinsicInterior_iff_eventually.1 hy).2] with z hz hzs
    exact hz (hL hzs)
  · -- Prolong the segment from a relative interior point of `D` in the fiber beyond `y`.
    obtain ⟨y₀, hy₀⟩ := hD.exists_mk_mem_intrinsicInterior hx
    have hy₀D : y₀ ∈ Prod.mk x ⁻¹' D := mem_preimage.2 (intrinsicInterior_subset hy₀)
    obtain ⟨z, hz, hyz⟩ := TauCeti.exists_mem_and_mem_openSegment_of_mem_intrinsicInterior hy
      (subset_affineSpan ℝ _ hy₀D)
    refine hD.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hy₀
      (subset_intrinsicClosure hz) ?_
    rw [← Prod.image_mk_openSegment_right]
    exact mem_image_of_mem _ hyz

end TopologicalVectorSpace

section Normed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {D : Set (E × F)} {x : E}

/-- **Closures of fibers** (Rockafellar, *Convex Analysis*, Theorem 6.8). Over a relative interior
point `x` of the projection of a convex set `D ⊆ E × F`, the fiber of the closure of `D` is the
closure of the fiber of `D`. -/
theorem preimage_prodMk_closure (hD : Convex ℝ D)
    (hx : x ∈ intrinsicInterior ℝ (Prod.fst '' D)) :
    Prod.mk x ⁻¹' closure D = closure (Prod.mk x ⁻¹' D) := by
  refine Subset.antisymm (fun y hy ↦ ?_) ((Continuous.prodMk_right x).closure_preimage_subset D)
  obtain ⟨y₀, hy₀⟩ := hD.exists_mk_mem_intrinsicInterior hx
  have hseg : openSegment ℝ y₀ y ⊆ Prod.mk x ⁻¹' D := by
    rw [← image_subset_iff, Prod.image_mk_openSegment_right]
    refine Subset.trans ?_ (intrinsicInterior_subset (𝕜 := ℝ))
    exact hD.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hy₀
      ((intrinsicClosure_eq_closure ℝ D).symm ▸ hy)
  exact closure_mono hseg (segment_subset_closure_openSegment (right_mem_segment ℝ y₀ y))

end Normed

end Convex
