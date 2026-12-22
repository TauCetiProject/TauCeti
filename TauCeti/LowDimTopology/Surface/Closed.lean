/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Manifold.ModelTransport.Genus
public import TauCeti.Geometry.Manifold.Orientation.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.EulerCharacteristic
public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Orientation
public import TauCeti.LowDimTopology.Surface.Basic

/-!
# Closed oriented surfaces with punctures

Let `M` be a closed connected surface charted on the plane, with a homological orientation `o`.
Read in the half-plane charts of `TauCeti.HalfSpaceModel 1 M` it is a compact surface with empty
boundary, so with a finite set `P` of punctures it is a surface in the sense of
`TauCeti.PuncturedSurface` (`TauCeti.PuncturedSurface.ofClosed`). The number of punctures is the
number of elements of `P`, and the surface `M ∖ P` has empty boundary. The underlying compact
surface has the genus of `M` (`TauCeti.HalfSpaceModel.genus_eq`).

The examples are the two-sphere with its outward-normal orientation, of genus `0`
(`TauCeti.RiemannSurface.genus_sphere`), and the flat torus `ℝ² / ℤ²` with the orientation of the
plane, of genus `1` (`TauCeti.FlatTorus.genus_eq_one`), with any finite set of punctures. In
particular these include the thrice-punctured sphere and the once-punctured torus.

## Main definitions

* `TauCeti.PuncturedSurface.ofClosed`: a closed connected oriented surface with punctures.
* `TauCeti.PuncturedSurface.sphere`: the two-sphere with punctures.
* `TauCeti.PuncturedSurface.flatTorus`: the flat torus with punctures.

## Main results

* `TauCeti.PuncturedSurface.boundary_carrier_ofClosed`: a closed surface with punctures has empty
  boundary.

## References

* B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton University Press, 2012,
  Section 1.1.
-/

public section

noncomputable section

open Metric Set

open scoped EuclideanSpace Manifold

namespace TauCeti

/-- The unit sphere of Euclidean three-space. -/
local notation "𝕊²" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

namespace PuncturedSurface

section OfClosed

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  (hM : IsClosedConnectedSurface M) (o : HomologicalOrientation M (EuclideanSpace ℝ (Fin 2)) 2)
  (P : Finset (HalfSpaceModel 1 M))

/-- **A closed connected oriented surface with punctures.** The surface `M` is read in half-plane
charts, in which every point is an interior point; its orientation is `o`, restricted to the
interior, and its punctures are the points of `P`. -/
def ofClosed : PuncturedSurface (HalfSpaceModel 1 M) where
  isCompactConnectedSurface := by
    obtain ⟨-, h₂, h₃, h₄⟩ := isClosedConnectedSurface_iff.1 hM
    exact isCompactConnectedSurface_iff.2 ⟨inferInstance, inferInstance, inferInstance,
      inferInstance⟩
  orientation := o.comap ((HalfSpaceModel.homeomorph 1 M).symm.isOpenEmbedding.comp
    ((𝓡∂ 2).isOpen_interior_of_finiteDimensional _).isOpenEmbedding_subtypeVal)
  punctures := P
  punctures_subset_interior := by
    rw [ModelWithCorners.interior_eq_univ]
    exact subset_univ _

/-- The orientation of a closed surface with punctures is that of the closed surface, restricted to
the interior. -/
@[simp]
theorem orientation_ofClosed :
    (ofClosed hM o P).orientation =
      o.comap ((HalfSpaceModel.homeomorph 1 M).symm.isOpenEmbedding.comp
        ((𝓡∂ 2).isOpen_interior_of_finiteDimensional _).isOpenEmbedding_subtypeVal) :=
  (rfl)

@[simp]
theorem punctures_ofClosed : (ofClosed hM o P).punctures = P :=
  (rfl)

@[simp]
theorem numPunctures_ofClosed : (ofClosed hM o P).numPunctures = P.card := by
  rw [numPunctures_def, punctures_ofClosed]

/-- A closed surface with punctures has empty boundary. -/
@[simp]
theorem boundary_carrier_ofClosed : (𝓡∂ 2).boundary (ofClosed hM o P).carrier = ∅ := by
  rw [← image_eq_empty (f := Subtype.val), image_boundary_carrier]
  exact ModelWithCorners.Boundaryless.boundary_eq_empty

end OfClosed

/-! ### The sphere and the torus -/

/-- **The two-sphere with punctures** `P`, with the outward-normal orientation of the unit sphere of
`ℝ³`. -/
def sphere (P : Finset (HalfSpaceModel 1 𝕊²)) : PuncturedSurface (HalfSpaceModel 1 𝕊²) :=
  ofClosed (isClosedConnectedSurface 𝕊²)
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation
      |>.toHomologicalOrientation finrank_euclideanSpace_fin) P

theorem sphere_def (P : Finset (HalfSpaceModel 1 𝕊²)) :
    sphere P = ofClosed (isClosedConnectedSurface 𝕊²)
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation
        |>.toHomologicalOrientation finrank_euclideanSpace_fin) P :=
  (rfl)

/-- The orientation of the punctured sphere is the outward-normal orientation, restricted to the
interior. -/
@[simp]
theorem orientation_sphere (P : Finset (HalfSpaceModel 1 𝕊²)) :
    (sphere P).orientation =
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation
        |>.toHomologicalOrientation finrank_euclideanSpace_fin).comap
        ((HalfSpaceModel.homeomorph 1 𝕊²).symm.isOpenEmbedding.comp
          ((𝓡∂ 2).isOpen_interior_of_finiteDimensional _).isOpenEmbedding_subtypeVal) :=
  orientation_ofClosed _ _ _

@[simp]
theorem punctures_sphere (P : Finset (HalfSpaceModel 1 𝕊²)) : (sphere P).punctures = P :=
  punctures_ofClosed _ _ _

/-- The sphere punctured at the points of `P` has `P.card` punctures. -/
@[simp]
theorem numPunctures_sphere (P : Finset (HalfSpaceModel 1 𝕊²)) :
    (sphere P).numPunctures = P.card :=
  numPunctures_ofClosed _ _ _

/-- The punctured sphere has empty boundary. -/
@[simp]
theorem boundary_carrier_sphere (P : Finset (HalfSpaceModel 1 𝕊²)) :
    (𝓡∂ 2).boundary (sphere P).carrier = ∅ :=
  boundary_carrier_ofClosed _ _ _

/-- **The flat torus `ℝ² / ℤ²` with punctures** `P`, with the orientation of the plane. -/
def flatTorus (P : Finset (HalfSpaceModel 1 (FlatTorus 2))) :
    PuncturedSurface (HalfSpaceModel 1 (FlatTorus 2)) :=
  ofClosed (isClosedConnectedSurface (FlatTorus 2))
    ((FlatTorus.orientation 2).toHomologicalOrientation finrank_euclideanSpace_fin) P

theorem flatTorus_def (P : Finset (HalfSpaceModel 1 (FlatTorus 2))) :
    flatTorus P = ofClosed (isClosedConnectedSurface (FlatTorus 2))
      ((FlatTorus.orientation 2).toHomologicalOrientation finrank_euclideanSpace_fin) P :=
  (rfl)

/-- The orientation of the punctured flat torus is that of the plane, restricted to the interior. -/
@[simp]
theorem orientation_flatTorus (P : Finset (HalfSpaceModel 1 (FlatTorus 2))) :
    (flatTorus P).orientation =
      ((FlatTorus.orientation 2).toHomologicalOrientation finrank_euclideanSpace_fin).comap
        ((HalfSpaceModel.homeomorph 1 (FlatTorus 2)).symm.isOpenEmbedding.comp
          ((𝓡∂ 2).isOpen_interior_of_finiteDimensional _).isOpenEmbedding_subtypeVal) :=
  orientation_ofClosed _ _ _

@[simp]
theorem punctures_flatTorus (P : Finset (HalfSpaceModel 1 (FlatTorus 2))) :
    (flatTorus P).punctures = P :=
  punctures_ofClosed _ _ _

/-- The flat torus punctured at the points of `P` has `P.card` punctures. -/
@[simp]
theorem numPunctures_flatTorus (P : Finset (HalfSpaceModel 1 (FlatTorus 2))) :
    (flatTorus P).numPunctures = P.card :=
  numPunctures_ofClosed _ _ _

/-- The punctured flat torus has empty boundary. -/
@[simp]
theorem boundary_carrier_flatTorus (P : Finset (HalfSpaceModel 1 (FlatTorus 2))) :
    (𝓡∂ 2).boundary (flatTorus P).carrier = ∅ :=
  boundary_carrier_ofClosed _ _ _

end PuncturedSurface

end TauCeti
