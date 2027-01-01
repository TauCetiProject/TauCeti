/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
public import TauCeti.Geometry.Toric.Algebraic.Fan.Basic
import TauCeti.Geometry.Convex.Cone.Face.Intrinsic

/-!
# The relative interiors of the cones of a fan

Among the cones of a fan that contain a given point of its support there is a least one, the carrier
of the point. It is the only cone of the fan whose relative interior contains the point, so the
relative interiors of the cones of a fan partition its support. Sums over the lattice points of the
support can therefore be taken cone by cone.

## Main statements

* `TauCeti.Toric.Fan.isLeast_cone_iff_mem_intrinsicInterior`: a cone of a fan is the least one
  containing a point if and only if the point lies in its relative interior.
* `TauCeti.Toric.Fan.existsUnique_mem_intrinsicInterior`,
  `TauCeti.Toric.Fan.pairwiseDisjoint_intrinsicInterior` and
  `TauCeti.Toric.Fan.biUnion_intrinsicInterior`: the relative interiors of the cones of a fan
  partition its support.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, 2nd ed., Cambridge University Press, 2012,
  §4.5.
* C. Defant, the repository `AxiomMath/EnumerativeCombinatorics`
  (<https://github.com/AxiomMath/EnumerativeCombinatorics>), commit `21382f1`, Apache-2.0. Its file
  `EnumerativeCombinatorics/Polyhedral/TriangulationPoset.lean` proves for triangulations of a cone
  that a cone containing a given point, with no strictly smaller cone of the triangulation
  containing it, is the least cone of the triangulation containing it
  (`IsTriangulation.le_of_mem_of_forall_lt_not_mem`).
-/

public section

namespace TauCeti.Toric.Fan

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V} (Φ : Fan i)
  {σ : PointedCone ℝ V} {x : V} [TopologicalSpace V] [ContinuousSMul ℝ V]

/-- The relative interiors of distinct cones of a fan are disjoint. -/
theorem pairwiseDisjoint_intrinsicInterior [ContinuousAdd V] :
    Φ.cones.PairwiseDisjoint fun σ ↦ intrinsicInterior ℝ (σ : Set V) :=
  fun _ hσ _ hτ hne ↦ Set.disjoint_left.2 fun _ hxσ hxτ ↦ hne <|
    have hx := Submodule.mem_inf.2 ⟨intrinsicInterior_subset hxσ, intrinsicInterior_subset hxτ⟩
    ((Φ.inf_isFaceOf_left hσ hτ).eq_of_mem_intrinsicInterior hx hxσ).symm.trans
      ((Φ.inf_isFaceOf_right hσ hτ).eq_of_mem_intrinsicInterior hx hxτ)

variable [IsTopologicalAddGroup V] [T2Space V]

/-- A cone of a fan is the least cone of the fan containing `x` if and only if `x` lies in its
relative interior. -/
theorem isLeast_cone_iff_mem_intrinsicInterior :
    IsLeast {τ ∈ Φ.cones | x ∈ τ} σ ↔ σ ∈ Φ.cones ∧ x ∈ intrinsicInterior ℝ (σ : Set V) := by
  have := Φ.lattice.finiteDimensional
  rw [PointedCone.mem_intrinsicInterior_iff]
  refine ⟨fun h ↦ ⟨h.1.1, h.1.2, fun F hF hxF ↦
    hF.le.antisymm (h.2 ⟨Φ.mem_of_isFaceOf h.1.1 hF, hxF⟩)⟩,
    fun ⟨hσ, hxσ, hface⟩ ↦ ⟨⟨hσ, hxσ⟩, fun τ ⟨hτ, hxτ⟩ ↦ ?_⟩⟩
  exact inf_eq_left.1 (hface _ (Φ.inf_isFaceOf_left hσ hτ) ⟨hxσ, hxτ⟩)

/-- Every point of the support of a fan lies in the relative interior of exactly one of its
cones. -/
theorem existsUnique_mem_intrinsicInterior (hx : x ∈ Φ.support) :
    ∃! σ, σ ∈ Φ.cones ∧ x ∈ intrinsicInterior ℝ (σ : Set V) := by
  simp_rw [← isLeast_cone_iff_mem_intrinsicInterior]
  obtain ⟨σ, hσ⟩ := Φ.exists_isLeast_cone_subset (A := {x}) (by simpa using hx)
  simp only [Set.singleton_subset_iff, SetLike.mem_coe] at hσ
  exact ⟨σ, hσ, fun _ hτ ↦ hτ.unique hσ⟩

/-- The relative interiors of the cones of a fan cover its support. -/
@[simp]
theorem biUnion_intrinsicInterior :
    ⋃ σ ∈ Φ.cones, intrinsicInterior ℝ (σ : Set V) = Φ.support := by
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun _ hσ ↦
    intrinsicInterior_subset.trans (Φ.subset_support hσ)) fun x hx ↦ ?_
  obtain ⟨σ, ⟨hσ, hxσ⟩, -⟩ := Φ.existsUnique_mem_intrinsicInterior hx
  exact Set.mem_biUnion hσ hxσ

end TauCeti.Toric.Fan
