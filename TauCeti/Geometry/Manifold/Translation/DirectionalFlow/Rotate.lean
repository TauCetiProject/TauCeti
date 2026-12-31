/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Translation.DirectionalFlow.Basic
public import TauCeti.Geometry.Manifold.Translation.Rotate

/-!
# The directional flows of a rotated translation surface

Let `T` be a translation surface and `T.rotate η` the translation surface with all charts multiplied
by the unit complex number `η`. The straight lines of direction `θ` of `T` are the straight lines of
direction `η * θ` of `T.rotate η`, so rotating the surface reduces statements about its directional
flows to the flow in one fixed direction. The flat area does not change
(`TauCeti.TranslationSurface.area_rotate`).

## Main results

* `TauCeti.TranslationSurface.leaf_rotate`, `TauCeti.TranslationSurface.singularLeaves_rotate`,
  `TauCeti.TranslationSurface.directionalFlow_rotate`: the leaves, the singular leaves and the
  directional flow of direction `η * θ` of the rotated surface are those of direction `θ` of the
  surface.

## References

* J. Chaika, G. Forni, *Weakly mixing polygonal billiards*, Section 1 (the directional flows of a
  translation surface).
-/

public section

open Set
open scoped Manifold

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X] [T2Space X]

namespace TranslationSurface

variable (T : TranslationSurface X) (η θ : Circle)

/-- The rotated surface has the same trajectories, with the direction multiplied by `η`: the
domain. -/
private theorem mem_flowDomain_rotate_iff {t : ℝ} (x : ↥(T.rotate η).conePointsᶜ) :
    (t, x) ∈ flowDomain ((T.rotate η).directionField (η * θ)) ↔
      (t, ⟨x, T.conePoints_rotate η ▸ x.property⟩) ∈
        flowDomain (T.directionField θ) := by
  rw [directionField, Circle.coe_mul, mem_flowDomain_parallelVectorField_rotate_iff,
    complConePointsRotate_apply]

/-- The rotated surface has the same trajectories, with the direction multiplied by `η`: the
flow. -/
private theorem coe_flowOf_rotate (t : ℝ) (x : ↥(T.rotate η).conePointsᶜ) :
    ((flowOf ((T.rotate η).directionField (η * θ)) t x : ↥(T.rotate η).conePointsᶜ) : X) =
      (flowOf (T.directionField θ) t ⟨x, T.conePoints_rotate η ▸ x.property⟩ :
        ↥T.conePointsᶜ) := by
  rw [← complConePointsRotate_apply, directionField, Circle.coe_mul,
    ← complConePointsRotate_flowOf_parallelVectorField, complConePointsRotate_apply]

/-- **The leaves of the rotated surface** in the direction `η * θ` are those of the surface in the
direction `θ`. -/
@[simp]
theorem leaf_rotate (x : ↥(T.rotate η).conePointsᶜ) :
    (T.rotate η).leaf (η * θ) x = T.leaf θ ⟨x, T.conePoints_rotate η ▸ x.property⟩ := by
  ext y
  rw [mem_leaf_iff, mem_leaf_iff]
  exact exists_congr fun t ↦ and_congr (T.mem_flowDomain_rotate_iff η θ x)
    (by rw [T.coe_flowOf_rotate η θ t x])

/-- **The singular leaves of the rotated surface** in the direction `η * θ` are those of the surface
in the direction `θ`. -/
@[simp]
theorem singularLeaves_rotate :
    (T.rotate η).singularLeaves (η * θ) = T.singularLeaves θ := by
  ext x
  by_cases hx : x ∈ T.conePoints
  · exact iff_of_true ((T.rotate η).conePoints_subset_singularLeaves _ (by simpa using hx))
      (T.conePoints_subset_singularLeaves _ hx)
  · lift x to ↥(T.rotate η).conePointsᶜ using by simpa using hx
    rw [coe_mem_singularLeaves_iff]
    simp only [mem_flowDomain_rotate_iff]
    exact (coe_mem_singularLeaves_iff (T := T) (x := ⟨x, hx⟩)).symm

/-- **The directional flow of the rotated surface** in the direction `η * θ` is the directional flow
of the surface in the direction `θ`. -/
@[simp]
theorem directionalFlow_rotate (t : ℝ) :
    (T.rotate η).directionalFlow (η * θ) t = T.directionalFlow θ t := by
  ext x
  by_cases hx : x ∈ T.singularLeaves θ
  · rw [directionalFlow_of_mem_singularLeaves hx,
      directionalFlow_of_mem_singularLeaves (by rwa [singularLeaves_rotate])]
  · have hx' : x ∉ (T.rotate η).singularLeaves (η * θ) := by rwa [singularLeaves_rotate]
    lift x to ↥(T.rotate η).conePointsᶜ using mem_compl_conePoints_of_notMem_singularLeaves hx'
    rw [directionalFlow_coe hx', coe_flowOf_rotate]
    exact (directionalFlow_coe (T := T)
      (x := ⟨x, T.conePoints_rotate η ▸ x.property⟩) hx t).symm

end TranslationSurface

end TauCeti
