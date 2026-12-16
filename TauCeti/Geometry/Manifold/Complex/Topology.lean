/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Geometry.Manifold.Topology

/-!
# Topology of spaces charted over `ℂ`

A charted space over `ℂ` is locally path-connected and semilocally simply connected. These are the
instance forms of `ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace` and
`ModelWithCorners.semilocallySimplyConnectedSpace` for the chart carrier `ℂ`; they let the generic
covering-space constructions apply to complex manifolds without additional topological hypotheses.

## Main results

* `TauCeti.ComplexManifold.instLocallyPathConnectedSpace`: a charted space over `ℂ` is locally
  path-connected.
* `TauCeti.ComplexManifold.instSemilocallySimplyConnectedSpace`: a charted space over `ℂ` is
  semilocally simply connected.
-/

public section

open scoped Manifold

namespace TauCeti

namespace ComplexManifold

/-- A charted space over `ℂ` is locally path-connected. This is the instance form of
`ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace`. -/
instance (priority := low) instLocallyPathConnectedSpace {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] : LocallyPathConnectedSpace M :=
  (𝓘(ℂ, ℂ)).locallyPathConnectedSpace_of_chartedSpace M

/-- A charted space over `ℂ` is semilocally simply connected. This is the instance form of
`ModelWithCorners.semilocallySimplyConnectedSpace`. -/
instance (priority := low) instSemilocallySimplyConnectedSpace {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] : TauCeti.SemilocallySimplyConnectedSpace M :=
  (𝓘(ℂ, ℂ)).semilocallySimplyConnectedSpace M

end ComplexManifold

end TauCeti

end
