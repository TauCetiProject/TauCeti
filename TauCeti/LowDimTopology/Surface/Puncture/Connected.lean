/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Surface.Orientation.MappingClass

/-!
# Punctured surfaces are path-connected

A punctured surface `S = Σ ∖ P` is path-connected: `Σ` is connected and each puncture has
connected deleted neighbourhoods, so removing the finitely many punctures keeps it connected
(`TauCeti.HasConnectedPunctureBasis.isConnected_compl`), and a surface is locally path-connected.

## Main declarations

* `TauCeti.PuncturedSurface.isConnected_carrier`,
  `TauCeti.PuncturedSurface.connectedSpace_carrier`: the punctured surface is connected.
* `TauCeti.PuncturedSurface.locallyPathConnectedSpace_carrier`: it is locally path-connected.
* `TauCeti.PuncturedSurface.pathConnectedSpace_carrier`: it is path-connected.
-/

public section

open Topology

namespace TauCeti.PuncturedSurface

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 2) X]
  (S : PuncturedSurface X)

/-- **A punctured surface is connected.** -/
theorem isConnected_carrier : IsConnected (S.carrier : Set X) :=
  have := S.connectedSpace
  S.hasConnectedPunctureBasis.isConnected_compl S.punctures.finite_toSet

/-- A punctured surface is locally path-connected, as an open subset of a surface. -/
instance locallyPathConnectedSpace_carrier : LocallyPathConnectedSpace S.carrier :=
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) X
  S.carrier.isOpen.locallyPathConnectedSpace

/-- A punctured surface is connected. -/
instance connectedSpace_carrier : ConnectedSpace S.carrier :=
  isConnected_iff_connectedSpace.1 S.isConnected_carrier

/-- **A punctured surface is path-connected.** -/
instance pathConnectedSpace_carrier : PathConnectedSpace S.carrier :=
  pathConnectedSpace_iff_connectedSpace.2 inferInstance

end TauCeti.PuncturedSurface
