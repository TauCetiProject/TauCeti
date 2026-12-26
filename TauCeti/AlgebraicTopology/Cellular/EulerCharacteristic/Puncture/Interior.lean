/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Topology.Triangulable.FiniteCWType
public import TauCeti.Topology.Triangulable.Puncture
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Puncture
import TauCeti.Geometry.Manifold.Boundary.Collar.Interior.Basic
import TauCeti.Geometry.Manifold.Boundary.Interior

/-!
# Euler characteristic after puncturing the interior of a manifold with boundary

For a Hausdorff topological manifold `X` of dimension `d ≥ 1` with compact boundary, let
`S` be a finite set in the manifold interior. If `X` and its punctured complement have
finite CW type, the Euler characteristic of the complement is `χ(X) - (-1)ᵈ · #S`.
In particular, deleting finitely many interior points of a compact triangulable surface
with boundary lowers its Euler characteristic by the number of points.

Both `X` and the punctured complement are homotopy equivalent to their interiors by
`TauCeti.interiorHomotopyEquiv`. The punctures leave the boundary compact, so the
boundaryless formula `TauCeti.eulerChar_compl_of_finite` applies to the interior of `X`.
That formula uses the radial retraction of each punctured coordinate ball in the open
cover calculation. For a corresponding radial deformation of retained disks, see
[`FiniteRetainedBoundaryData.radialStrongDeformation`](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Topology/FiniteRetainedRadialDeformation.lean#L379).

## Main results

* `TauCeti.eulerChar_compl_of_finite_subset_interior` gives the interior-puncture formula
  for topological manifolds with compact boundary.
* `TauCeti.IsTriangulable.eulerChar_compl_of_finite_subset_interior` gives the formula for
  compact triangulable surfaces, including surfaces with boundary.
-/

public section

open Set Topology TopologicalSpace
open scoped ContinuousMap Manifold

namespace TauCeti

universe u v

variable {X : Type u} [TopologicalSpace X] {S : Set X}

/-- Removing a finite set of interior points from a Hausdorff `(n + 1)`-manifold with
compact boundary changes its Euler characteristic by `-(-1) ^ (n + 1) * S.ncard`,
provided the manifold and the punctured complement have finite CW type. -/
theorem eulerChar_compl_of_finite_subset_interior {n : ℕ}
    [T2Space X] [ChartedSpace (EuclideanHalfSpace (n + 1)) X]
    [FiniteCWType X] [FiniteCWType ↥Sᶜ]
    (hK : IsCompact ((𝓡∂ (n + 1)).boundary X)) (hS : S.Finite)
    (hSint : S ⊆ (𝓡∂ (n + 1)).interior X) :
    eulerChar ↥Sᶜ = eulerChar X - (-1) ^ (n + 1) * S.ncard := by
  let I := 𝓡∂ (n + 1)
  let U : Opens X := ⟨Sᶜ, hS.isClosed.isOpen_compl⟩
  have hKU : IsCompact (I.boundary U) := by
    rw [I.boundary_open]
    refine IsInducing.subtypeVal.isCompact_preimage' hK ?_
    rw [Subtype.range_coe, ← I.compl_interior]
    exact compl_subset_compl.mpr hSint
  let T : Set (I.interior X) := Subtype.val ⁻¹' S
  let e : I.interior U ≃ₜ ↥Tᶜ :=
    (I.isOpenEmbedding_interiorOpensInclusion U).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (I.range_interiorOpensInclusion U))
  let eX := interiorHomotopyEquiv (n := n) hK
  let eU : ↥Tᶜ ≃ₕ ↥Sᶜ :=
    e.symm.toHomotopyEquiv.trans (interiorHomotopyEquiv (n := n) hKU)
  let _ := eX.finiteCWType
  let _ := eU.finiteCWType
  have hT : T.Finite := hS.preimage Subtype.val_injective.injOn
  have hcard : T.ncard = S.ncard := ncard_preimage_of_injective_subset_range
    Subtype.val_injective (by simpa only [Subtype.range_coe] using hSint)
  simpa only [eU.eulerChar_eq, eX.eulerChar_eq, hcard, finrank_euclideanSpace_fin] using
    eulerChar_compl_of_finite (E := EuclideanSpace ℝ (Fin (n + 1))) hT

/-- Removing a finite set of interior points from a compact triangulable surface lowers
its Euler characteristic by the number of points. The surface may have boundary. Its
triangulation supplies Hausdorffness and the finite CW models. -/
theorem IsTriangulable.eulerChar_compl_of_finite_subset_interior
    [CompactSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
    (htri : IsTriangulable.{v} X) (hS : S.Finite) (hSint : S ⊆ (𝓡∂ 2).interior X) :
    let _ := htri.finiteCWType
    let _ := hS.finiteCWType_compl_of_isTriangulable htri
    eulerChar ↥Sᶜ = eulerChar X - S.ncard := by
  let _ : T2Space X := by
    obtain ⟨_, _, ⟨e⟩⟩ := (isTriangulable_iff X).mp htri
    exact e.t2Space
  let _ := htri.finiteCWType
  let _ := hS.finiteCWType_compl_of_isTriangulable htri
  simpa using TauCeti.eulerChar_compl_of_finite_subset_interior (n := 1)
    ((𝓡∂ 2).isClosed_boundary_of_finiteDimensional X).isCompact hS hSint

end TauCeti
