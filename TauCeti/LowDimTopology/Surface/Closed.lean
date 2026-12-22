/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.LatticeQuotient
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Manifold.ModelTransport.HalfSpace
public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Orientation
public import TauCeti.LowDimTopology.Surface.Basic
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected

/-!
# Closed oriented surfaces with punctures

Let `M` be a closed connected surface charted on the plane, with a homological orientation `o`.
Read in the half-plane charts of `TauCeti.HalfSpaceModel 1 M` it is a compact surface with empty
boundary, so with a finite set `P` of punctures it is a surface in the sense of
`TauCeti.PuncturedSurface` (`TauCeti.PuncturedSurface.ofClosed`). The number of punctures is the
number of elements of `P`, the surface `M ∖ P` has empty boundary, and the genus of the underlying
compact surface is the genus of `M`.

The examples are the two-sphere, of genus `0`, and the flat torus `ℝ² / ℤ²`, of genus `1`, with any
finite set of punctures. In particular these include the thrice-punctured sphere and the
once-punctured torus.

## Main definitions

* `TauCeti.PuncturedSurface.ofClosed`: a closed connected oriented surface with punctures.
* `TauCeti.PuncturedSurface.sphere`: the two-sphere with punctures.
* `TauCeti.PuncturedSurface.flatTorus`: the flat torus with punctures.

## Main results

* `TauCeti.PuncturedSurface.boundary_carrier_ofClosed`: a closed surface with punctures has empty
  boundary.
* `TauCeti.HalfSpaceModel.genus_eq`: the half-plane charts do not change the genus.
* `TauCeti.HalfSpaceModel.genus_sphere`, `TauCeti.HalfSpaceModel.genus_flatTorus`: the genera of
  the two examples.

## References

* B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton University Press, 2012,
  Section 1.1.
-/

public section

noncomputable section

open Metric Set

open scoped Manifold

namespace TauCeti

/-- The unit sphere of Euclidean three-space. -/
local notation "𝕊²" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

namespace HalfSpaceModel

instance instFiniteCWType (n : ℕ) (M : Type*) [TopologicalSpace M] [FiniteCWType M] :
    FiniteCWType (HalfSpaceModel n M) :=
  (homeomorph n M).symm.finiteCWType

/-- Passing to half-space charts does not change the genus. -/
@[simp]
theorem genus_eq (n : ℕ) (M : Type*) [TopologicalSpace M] [FiniteCWType M] :
    RiemannSurface.genus (HalfSpaceModel n M) = RiemannSurface.genus M :=
  (homeomorph n M).symm.toHomotopyEquiv.genus_eq

/-- The two-sphere has genus `0`. -/
theorem genus_sphere : RiemannSurface.genus (HalfSpaceModel 1 𝕊²) = 0 :=
  (homeomorph 1 𝕊²).symm.toHomotopyEquiv.genus_eq_zero

end HalfSpaceModel

instance FlatTorus.instFiniteCWType (n : ℕ) : FiniteCWType (FlatTorus n) :=
  inferInstanceAs (FiniteCWType (AddAction.orbitRel.Quotient (FlatTorus.lattice n) _))

/-- The flat torus `ℝ² / ℤ²` has genus `1`. -/
theorem HalfSpaceModel.genus_flatTorus :
    RiemannSurface.genus (HalfSpaceModel 1 (FlatTorus 2)) = 1 := by
  rw [genus_eq]
  exact (FlatTorus.lattice 2).genus_orbitRelQuotient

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

/-- The two-sphere is a closed connected surface. -/
theorem _root_.TauCeti.isClosedConnectedSurface_sphere : IsClosedConnectedSurface 𝕊² :=
  isClosedConnectedSurface 𝕊²

/-- An orientation of the two-sphere, which exists because the sphere is simply connected. -/
def _root_.TauCeti.twoSphereOrientation :
    HomologicalOrientation 𝕊² (EuclideanSpace ℝ (Fin 2)) 2 :=
  (HomologicalOrientation.nonempty_of_simplyConnectedSpace finrank_euclideanSpace_fin).some

/-- **The two-sphere with punctures** `P`. -/
def sphere (P : Finset (HalfSpaceModel 1 𝕊²)) : PuncturedSurface (HalfSpaceModel 1 𝕊²) :=
  ofClosed isClosedConnectedSurface_sphere twoSphereOrientation P

theorem sphere_def (P : Finset (HalfSpaceModel 1 𝕊²)) :
    sphere P = ofClosed isClosedConnectedSurface_sphere twoSphereOrientation P :=
  (rfl)

@[simp]
theorem punctures_sphere (P : Finset (HalfSpaceModel 1 𝕊²)) : (sphere P).punctures = P :=
  (rfl)

/-- The sphere punctured at the points of `P` has `P.card` punctures. -/
@[simp]
theorem numPunctures_sphere (P : Finset (HalfSpaceModel 1 𝕊²)) :
    (sphere P).numPunctures = P.card :=
  numPunctures_ofClosed _ _ _

/-- The flat torus is a closed connected surface. -/
theorem _root_.TauCeti.isClosedConnectedSurface_flatTorus :
    IsClosedConnectedSurface (FlatTorus 2) :=
  isClosedConnectedSurface (FlatTorus 2)

/-- **The flat torus `ℝ² / ℤ²` with punctures** `P`, with the orientation of the plane. -/
def flatTorus (P : Finset (HalfSpaceModel 1 (FlatTorus 2))) :
    PuncturedSurface (HalfSpaceModel 1 (FlatTorus 2)) :=
  ofClosed isClosedConnectedSurface_flatTorus
    ((FlatTorus.orientation 2).toHomologicalOrientation finrank_euclideanSpace_fin) P

theorem flatTorus_def (P : Finset (HalfSpaceModel 1 (FlatTorus 2))) :
    flatTorus P = ofClosed isClosedConnectedSurface_flatTorus
      ((FlatTorus.orientation 2).toHomologicalOrientation finrank_euclideanSpace_fin) P :=
  (rfl)

@[simp]
theorem punctures_flatTorus (P : Finset (HalfSpaceModel 1 (FlatTorus 2))) :
    (flatTorus P).punctures = P :=
  (rfl)

/-- The flat torus punctured at the points of `P` has `P.card` punctures. -/
@[simp]
theorem numPunctures_flatTorus (P : Finset (HalfSpaceModel 1 (FlatTorus 2))) :
    (flatTorus P).numPunctures = P.card :=
  numPunctures_ofClosed _ _ _

end PuncturedSurface

end TauCeti
