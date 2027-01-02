/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Interior
public import TauCeti.Topology.ClusterSet

import TauCeti.Geometry.Manifold.Topology

/-!
# Preconnected approach to the manifold interior

`ModelWithCorners.isPreconnectedApproachAt_interior_of_finiteDimensional` gives preconnected
approach regions from the intrinsic interior near any point of a finite-dimensional charted space
with locally connected model. It applies
`ModelWithCorners.isPreconnected_interior_of_finiteDimensional` to connected open neighborhoods and
uses `ModelWithCorners.interior_open` to read their interiors in the ambient space.

`ModelWithCorners.isPreconnectedApproachAt_interior_of_locallyCompactSpace` gives the same
approach at boundary points assuming only local compactness of the charted space. A boundary
point forces the model field to be real or complex and the model to be finite-dimensional.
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

/-- At a boundary point of a locally compact charted space with corners, every neighborhood
contains a neighborhood whose intersection with the intrinsic interior is preconnected. -/
theorem isPreconnectedApproachAt_interior_of_locallyCompactSpace
    {𝕜 : Type u} [NontriviallyNormedField 𝕜] {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type w} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) {M : Type z} [TopologicalSpace M]
    [ChartedSpace H M] [LocallyCompactSpace M] {x : M} (hx : x ∉ I.interior M) :
    TauCeti.IsPreconnectedApproachAt (I.interior M) x := by
  have h : (I.boundary M).Nonempty := ⟨x, by rwa [← I.compl_interior]⟩
  have : FiniteDimensional 𝕜 E := I.finiteDimensional_of_nonempty_boundary h
  have : IsRCLikeNormedField 𝕜 := I.isRCLikeNormedField_of_nonempty_boundary h
  let := IsRCLikeNormedField.rclike 𝕜
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  let : LocallyPathConnectedSpace H := I.locallyPathConnectedSpace
  exact I.isPreconnectedApproachAt_interior_of_finiteDimensional x

end ModelWithCorners
