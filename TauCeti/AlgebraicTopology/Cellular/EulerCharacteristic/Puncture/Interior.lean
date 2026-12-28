/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Topology.Triangulable.FiniteCWType
public import TauCeti.Topology.Triangulable.Puncture
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Puncture
import TauCeti.Geometry.Manifold.Boundary.Interior

/-!
# Euler characteristic after puncturing the interior of a manifold with corners

For a Hausdorff space `X` charted on a real model with corners of dimension `d`, let `S` be a
finite set in the manifold interior. If `X` and its punctured complement have finite CW type,
the Euler characteristic of the complement is `χ(X) - (-1)ᵈ · #S`. In particular, deleting
finitely many interior points of a compact triangulable surface with boundary lowers its Euler
characteristic by the number of points.

The manifold interior is an open charted subset of `X`. Apply
`TauCeti.eulerChar_compl_of_finite_of_subset_open` to take the coordinate balls in this interior
and compute the Euler characteristic by an open cover of `X`. The calculation uses the radial
retraction of each punctured coordinate ball. For a corresponding radial deformation of retained
disks, see
[`FiniteRetainedBoundaryData.radialStrongDeformation`](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Topology/FiniteRetainedRadialDeformation.lean#L379).

## Main results

* `TauCeti.eulerChar_compl_of_finite_subset_interior` gives the interior-puncture formula
  for finite-dimensional real models with corners.
* `TauCeti.IsTriangulable.eulerChar_compl_of_finite_subset_interior` gives the formula for
  compact triangulable spaces with such a model.
* `TauCeti.IsTriangulable.eulerChar_compl_of_finite_subset_interior_surface` gives the formula
  for compact triangulable surfaces with boundary.
-/

public section

open Module Set
open scoped Manifold

namespace TauCeti

universe u v

variable {X : Type u} [TopologicalSpace X] {S : Set X}
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H]

/-- Removing a finite set of interior points from a Hausdorff space charted on a
finite-dimensional real model with corners changes its Euler characteristic by
`-(-1) ^ dim E · #S`, provided the ambient space and the punctured complement have finite CW
type. -/
theorem eulerChar_compl_of_finite_subset_interior (I : ModelWithCorners ℝ E H)
    [T2Space X] [ChartedSpace H X] [FiniteCWType X] [FiniteCWType ↥Sᶜ]
    (hS : S.Finite) (hSint : S ⊆ I.interior X) :
    eulerChar ↥Sᶜ = eulerChar X - (-1) ^ finrank ℝ E * S.ncard :=
  eulerChar_compl_of_finite_of_subset_open (E := E) (I.isOpen_interior_of_finiteDimensional X)
    hS hSint

/-- Removing a finite set of interior points from a compact triangulable space charted on a
finite-dimensional real model with corners changes its Euler characteristic by
`-(-1) ^ dim E · #S`. A triangulation supplies Hausdorffness and the finite CW models. -/
theorem IsTriangulable.eulerChar_compl_of_finite_subset_interior
    [CompactSpace X] [ChartedSpace H X]
    (htri : IsTriangulable.{v} X) (I : ModelWithCorners ℝ E H)
    (hS : S.Finite) (hSint : S ⊆ I.interior X) :
    let _ := htri.finiteCWType
    let _ := hS.finiteCWType_compl_of_isTriangulable htri
    eulerChar ↥Sᶜ = eulerChar X - (-1) ^ finrank ℝ E * S.ncard := by
  let _ : T2Space X := by
    obtain ⟨_, _, ⟨e⟩⟩ := (isTriangulable_iff X).mp htri
    exact e.t2Space
  let _ := htri.finiteCWType
  let _ := hS.finiteCWType_compl_of_isTriangulable htri
  exact TauCeti.eulerChar_compl_of_finite_subset_interior I hS hSint

/-- Removing a finite set of interior points from a compact triangulable surface lowers its
Euler characteristic by the number of points. The surface may have boundary. -/
theorem IsTriangulable.eulerChar_compl_of_finite_subset_interior_surface
    [CompactSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
    (htri : IsTriangulable.{v} X) (hS : S.Finite) (hSint : S ⊆ (𝓡∂ 2).interior X) :
    let _ := htri.finiteCWType
    let _ := hS.finiteCWType_compl_of_isTriangulable htri
    eulerChar ↥Sᶜ = eulerChar X - S.ncard := by
  simpa [finrank_euclideanSpace_fin] using
    htri.eulerChar_compl_of_finite_subset_interior (𝓡∂ 2) hS hSint

end TauCeti
