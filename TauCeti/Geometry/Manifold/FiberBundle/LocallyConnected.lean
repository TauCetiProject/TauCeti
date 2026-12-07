/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Basic
import TauCeti.Geometry.Manifold.Topology

/-!
# Local connectedness of the charted total space of a fibre bundle

The charted total space `TauCeti.ManifoldTotalSpace F E` of a fibre bundle whose base and model
fibre are real manifolds is a charted space on the model with corners `IB.prod IF`, so it is
locally path-connected (`ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace`) and hence
locally connected (`TauCeti.ManifoldTotalSpace.locallyConnectedSpace`). This is what lets
arguments about connected components, such as those for principal bundles in
`TauCeti.Geometry.Manifold.FiberBundle.Principal.Component`, apply to the total space.
-/

public section

open Bundle

namespace TauCeti

/-- **The charted total space of a fibre bundle of manifolds is locally connected**, like every
space charted on a model with corners
(`ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace`). -/
theorem ManifoldTotalSpace.locallyConnectedSpace {B : Type*} (F : Type*) (E : B → Type*)
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
    (IB : ModelWithCorners ℝ EB HB) [TopologicalSpace B] [ChartedSpace HB B]
    {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] {HF : Type*} [TopologicalSpace HF]
    (IF : ModelWithCorners ℝ EF HF) [TopologicalSpace F] [ChartedSpace HF F]
    [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] :
    LocallyConnectedSpace (ManifoldTotalSpace F E) :=
  have := (IB.prod IF).locallyPathConnectedSpace_of_chartedSpace (ManifoldTotalSpace F E)
  inferInstance

end TauCeti
