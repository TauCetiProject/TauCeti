/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Basic
public import TauCeti.Geometry.Manifold.Boundary.Charts
public import TauCeti.Geometry.Manifold.Instances.Comap.Basic
public import TauCeti.Topology.Connected.ComponentDecomposition

/-!
# Connected components of a manifold boundary

The connected components of a half-space manifold's boundary can be viewed either as open
subspaces of the boundary or as closed subspaces of the ambient manifold. The latter presentation
makes their attaching maps the literal subtype inclusions. A compact boundary is the disjoint
union of finitely many closed manifolds of dimension one less when the ambient space is Hausdorff.
-/

public noncomputable section

open Set Topology
open scoped Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

namespace TauCeti

/-- A compact boundary of a half-space manifold has finitely many components. -/
theorem finite_boundaryComponents (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [CompactSpace ((𝓡∂ (n + 1)).boundary M)] :
    Finite (ConnectedComponents ((𝓡∂ (n + 1)).boundary M)) := by
  let := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) ((𝓡∂ (n + 1)).boundary M)
  infer_instance

/-- The component quotient of a half-space manifold's boundary is discrete. This allows
`ConnectedComponents.sigmaCarrierInHomeomorph` to decompose the boundary into its ambient
component carriers. -/
instance instDiscreteTopologyBoundaryComponents :
    DiscreteTopology (ConnectedComponents ((𝓡∂ (n + 1)).boundary M)) := by
  let := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) ((𝓡∂ (n + 1)).boundary M)
  infer_instance

end TauCeti

namespace ConnectedComponents

open TauCeti

/-- Each boundary component is closed in the ambient manifold. -/
theorem isClosed_boundaryComponent (C : ConnectedComponents ((𝓡∂ (n + 1)).boundary M)) :
    IsClosed C.carrierIn := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
  rw [ConnectedComponents.carrierIn_mk]
  exact ((𝓡∂ (n + 1)).isClosed_boundary_of_finiteDimensional M).connectedComponentIn

/-- The ambient carrier of a boundary component inherits a boundaryless atlas from the boundary. -/
instance boundaryComponentChartedSpace (C : ConnectedComponents ((𝓡∂ (n + 1)).boundary M)) :
    ChartedSpace (EuclideanSpace ℝ (Fin n)) C.carrierIn :=
  C.isOpenEmbedding_inclusion_carrierIn.isLocalHomeomorph.chartedSpaceComap

/-- The boundary-component atlas is the pullback of the whole-boundary atlas along inclusion. -/
theorem boundaryComponentChartedSpace_eq_comap
    (C : ConnectedComponents ((𝓡∂ (n + 1)).boundary M)) :
    C.boundaryComponentChartedSpace =
      C.isOpenEmbedding_inclusion_carrierIn.isLocalHomeomorph.chartedSpaceComap :=
  (rfl)

/-- A compact component of a Hausdorff manifold boundary is a closed connected manifold.
In ambient dimension three it is a closed surface. -/
theorem isClosedConnectedManifold_boundaryComponent [T2Space M]
    (C : ConnectedComponents ((𝓡∂ (n + 1)).boundary M)) [CompactSpace C.carrierIn] :
    IsClosedConnectedManifold n C.carrierIn := by
  let := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) C.carrierIn
  let := isConnected_iff_connectedSpace.mp C.isConnected_carrierIn
  exact isClosedConnectedManifold n C.carrierIn

end ConnectedComponents
