/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.DehnSurgery.Distance
public import TauCeti.LowDimTopology.DehnSurgery.Framing

/-!
# Intersection numbers on the boundary torus of the solid torus

The boundary torus `∂V = ∂D² × S¹` of the solid torus `V = D² × S¹` is framed by its meridian
`μ = ∂D² × {1}` and its longitude `λ = {1} × S¹` (`TauCeti.SolidTorus.framedBoundaryTorus`), and
oriented so that `μ · λ = 1`. The twist `(z, w) ↦ (z wᵏ, w)` acts on `H₁(∂V; ℤ)` by
`(a, b) ↦ (a + k b, b)` and the reflection `(z, w) ↦ (conj z, w)` by `(a, b) ↦ (-a, b)`
(`TauCeti.SolidTorus.coord_singularHomologyMap_twist`,
`TauCeti.SolidTorus.coord_singularHomologyMap_conjDisc`). In the coordinates of
`TauCeti.FramedBoundaryTorus.intersectionForm_eq_coord` these matrices have determinants `1` and
`-1`, so the twist preserves intersection numbers and the reflection negates them.

## Main results

* `TauCeti.SolidTorus.intersectionForm_singularHomologyMap_twist`: the twist preserves
  intersection numbers on `∂V`.
* `TauCeti.SolidTorus.intersectionForm_singularHomologyMap_conjDisc`: the reflection negates
  intersection numbers on `∂V`.
-/

public section

noncomputable section

namespace TauCeti

open FramedBoundaryTorus

namespace SolidTorus

/-- **The twist preserves intersection numbers** on the boundary torus: it acts on `H₁(∂V; ℤ)` by
a matrix of determinant `1`. -/
@[simp]
theorem intersectionForm_singularHomologyMap_twist (k : ℤ) (x y : framedBoundaryTorus.H) :
    framedBoundaryTorus.basis.orientation.intersectionForm
        (ContinuousMap.singularHomologyMap ℤ 1
          ((twist k).sets (preimage_twist_range_boundaryInclusion k).symm).toContinuousMap x)
        (ContinuousMap.singularHomologyMap ℤ 1
          ((twist k).sets (preimage_twist_range_boundaryInclusion k).symm).toContinuousMap y) =
      framedBoundaryTorus.basis.orientation.intersectionForm x y := by
  -- `rw` cannot rewrite the left side: `singularHomologyMap` lands in the homology of the chain
  -- complex, which is `framedBoundaryTorus.H` only after unfolding `ofHomeomorph` and
  -- `singularHomologyFunctor`.
  refine (framedBoundaryTorus.intersectionForm_eq_coord _ _).trans ?_
  rw [coord_singularHomologyMap_twist, coord_singularHomologyMap_twist,
    FramedBoundaryTorus.intersectionForm_eq_coord]
  ring

/-- **The reflection reverses intersection numbers** on the boundary torus: it acts on
`H₁(∂V; ℤ)` by a matrix of determinant `-1`. -/
@[simp]
theorem intersectionForm_singularHomologyMap_conjDisc (x y : framedBoundaryTorus.H) :
    framedBoundaryTorus.basis.orientation.intersectionForm
        (ContinuousMap.singularHomologyMap ℤ 1
          (conjDisc.sets preimage_conjDisc_range_boundaryInclusion.symm).toContinuousMap x)
        (ContinuousMap.singularHomologyMap ℤ 1
          (conjDisc.sets preimage_conjDisc_range_boundaryInclusion.symm).toContinuousMap y) =
      -framedBoundaryTorus.basis.orientation.intersectionForm x y := by
  -- `rw` cannot rewrite the left side: `singularHomologyMap` lands in the homology of the chain
  -- complex, which is `framedBoundaryTorus.H` only after unfolding `ofHomeomorph` and
  -- `singularHomologyFunctor`.
  refine (framedBoundaryTorus.intersectionForm_eq_coord _ _).trans ?_
  rw [coord_singularHomologyMap_conjDisc, coord_singularHomologyMap_conjDisc,
    FramedBoundaryTorus.intersectionForm_eq_coord]
  ring

end SolidTorus

end TauCeti
