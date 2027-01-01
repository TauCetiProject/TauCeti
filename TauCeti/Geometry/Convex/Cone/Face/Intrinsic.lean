/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Geometry.Convex.Cone.Face.Basic
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.MinkowskiCaratheodory
import TauCeti.Geometry.Convex.Cone.Basic
import TauCeti.Geometry.Convex.Cone.Face.Exposed

/-!
# The relative interior of a cone and its faces

In a Hausdorff real topological vector space, the relative interior of a pointed cone with
finite-dimensional span is the complement of its proper faces: a point of the cone lies in the
relative interior exactly when no face other than the whole cone contains it. This describes the
relative interior without reference to the topology, and it is how the relative interiors of the
cones of a fan are compared.

## Main statements

* `PointedCone.IsFaceOf.eq_of_mem_intrinsicInterior`: a face meeting the relative interior of a cone
  is the whole cone. This holds over an ordered field and in any dimension.
* `PointedCone.mem_intrinsicInterior_iff`: a point lies in the relative interior of a cone with
  finite-dimensional span if and only if it lies in the cone and in none of its proper faces.
* `PointedCone.exists_isFaceOf_ne_mem_iff`: a point of such a cone lies in a proper face if and
  only if it is not in the relative interior.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, §18.
-/

public section

namespace PointedCone

/-- A face of a pointed cone containing a point of the relative interior of the cone is the whole
cone. -/
theorem IsFaceOf.eq_of_mem_intrinsicInterior {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul 𝕜 V] {F C : PointedCone 𝕜 V}
    (hF : F.IsFaceOf C) {x : V} (hxF : x ∈ F) (hx : x ∈ intrinsicInterior 𝕜 (C : Set V)) : F = C :=
  SetLike.coe_injective (hF.isExtreme.eq_of_mem_intrinsicInterior hxF hx)

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [T2Space V] {C : PointedCone ℝ V}
  [FiniteDimensional ℝ (Submodule.span ℝ (C : Set V))] {x : V}

/-- A point lies in the relative interior of a pointed cone with finite-dimensional span if and only
if it lies in the cone and the only face containing it is the cone itself. -/
theorem mem_intrinsicInterior_iff :
    x ∈ intrinsicInterior ℝ (C : Set V) ↔
      x ∈ C ∧ ∀ F : PointedCone ℝ V, F.IsFaceOf C → x ∈ F → F = C := by
  refine ⟨fun hx ↦ ⟨intrinsicInterior_subset hx, fun F hF hxF ↦
    hF.eq_of_mem_intrinsicInterior hxF hx⟩, fun ⟨hxC, hface⟩ ↦ ?_⟩
  -- The preimage `D` of `C` in its span is a cone in a finite-dimensional space, with image `C`.
  let f := (Submodule.span ℝ (C : Set V)).subtype
  have hf : Function.Injective f := Submodule.subtype_injective _
  let D := C.comap f
  have hD : D.map f = C := C.map_comap_span_subtype
  have himage := f.intrinsicInterior_image D.convex
  rw [← coe_map, hD] at himage
  rw [himage]
  refine ⟨⟨x, Submodule.subset_span hxC⟩, ?_, rfl⟩
  by_contra hx
  obtain ⟨S, hS, hxS, hlt⟩ := D.convex.exists_isExposed_mem_finrank_vectorSpan_lt hxC hx
  obtain ⟨F, hF, rfl⟩ := hS.exists_isFaceOf_coe_eq ⟨_, hxS⟩
  have hFC : F.map f = C := hface _ (by simpa only [hD] using hF.map f hf)
    (mem_map.2 ⟨_, hxS, rfl⟩)
  have hDF : D ≤ F := (map_le_map_iff_of_injective hf).1 (hD.trans hFC.symm).le
  exact hlt.ne (by rw [hF.le.antisymm hDF])

/-- A point of a pointed cone with finite-dimensional span lies in a proper face if and only if it
does not lie in the relative interior of the cone. -/
theorem exists_isFaceOf_ne_mem_iff (hx : x ∈ C) :
    (∃ F : PointedCone ℝ V, F.IsFaceOf C ∧ F ≠ C ∧ x ∈ F) ↔
      x ∉ intrinsicInterior ℝ (C : Set V) := by
  rw [mem_intrinsicInterior_iff]
  grind

end PointedCone
