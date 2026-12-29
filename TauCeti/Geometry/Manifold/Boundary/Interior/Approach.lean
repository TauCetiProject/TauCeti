/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Interior
public import TauCeti.Topology.ClusterSet

/-!
# Preconnected approach to the manifold interior

`ModelWithCorners.isPreconnectedApproachAt_interior_of_finiteDimensional` gives preconnected
approach regions from the intrinsic interior near any point of a finite-dimensional charted space
with locally connected model. It applies
`ModelWithCorners.isPreconnected_interior_of_finiteDimensional` to connected open neighborhoods and
uses `ModelWithCorners.interior_open` to read their interiors in the ambient space.
-/

public section

open Set Topology TopologicalSpace

namespace ModelWithCorners

universe u v w z

/-- Every neighborhood of a point in a finite-dimensional charted space with locally connected
model contains a neighborhood whose intersection with the intrinsic interior is preconnected. -/
theorem isPreconnectedApproachAt_interior_of_finiteDimensional
    {𝕜 : Type u} [NontriviallyNormedField 𝕜] {E : Type v} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] {H : Type w} [TopologicalSpace H]
    [LocallyConnectedSpace H] (I : ModelWithCorners 𝕜 E H) {M : Type z} [TopologicalSpace M]
    [ChartedSpace H M] (x : M) : TauCeti.IsPreconnectedApproachAt (I.interior M) x := by
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  rw [TauCeti.isPreconnectedApproachAt_def]
  intro s hs
  obtain ⟨V, ⟨hVo, hxV, hVc⟩, hVs⟩ :=
    (LocallyConnectedSpace.open_connected_basis x).mem_iff.mp hs
  let O : Opens M := ⟨V, hVo⟩
  let : PreconnectedSpace O := isPreconnected_iff_preconnectedSpace.mp hVc.isPreconnected
  have hImage : (Subtype.val : O → M) '' I.interior O = I.interior M ∩ V := by
    rw [I.interior_open]
    exact (Subtype.image_preimage_val V (I.interior M)).trans (inter_comm _ _)
  refine ⟨V, hVo.mem_nhds hxV, hVs, ?_⟩
  rw [← hImage]
  exact (I.isPreconnected_interior_of_finiteDimensional (M := O)).image _
    continuous_subtypeVal.continuousOn

end ModelWithCorners
