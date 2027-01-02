/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import TauCeti.Topology.Homeomorph.FinitePunctures.Basic
import TauCeti.Geometry.Manifold.Boundary.Interior
import TauCeti.Geometry.Manifold.Connected

/-!
# Connected punctured neighbourhoods of interior points

In a Hausdorff manifold with boundary modelled on a real space of dimension greater than one,
every interior point has a basis of compact neighbourhoods whose punctured versions are connected
(`TauCeti.hasConnectedPunctureBasis_of_subset_interior`). This is the local hypothesis
`TauCeti.HasConnectedPunctureBasis` under which a homeomorphism of the complement of finitely many
interior points extends across them.
-/

public section

open Filter Set Topology

namespace TauCeti

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [T2Space X]
  [ChartedSpace H X]

/-- In a Hausdorff manifold with boundary modelled on a real space of dimension greater than one,
interior points have a basis of compact neighbourhoods whose punctured versions are connected. -/
theorem hasConnectedPunctureBasis_of_subset_interior (hdim : 1 < Module.rank ℝ E) {P : Set X}
    (hP : P ⊆ I.interior X) : HasConnectedPunctureBasis P := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace H X
  rw [hasConnectedPunctureBasis_iff]
  intro p hp
  apply Filter.hasBasis_self.mpr
  intro U hU
  obtain ⟨K, hK, hKU, hKc⟩ := local_compact_nhds hU
  let z : I.interior X := ⟨p, hP hp⟩
  let i : I.interior X → X := Subtype.val
  have hi := (I.isOpen_interior_of_finiteDimensional X).isOpenEmbedding_subtypeVal
  obtain ⟨V, hV, hVK, hconn⟩ := exists_mem_nhds_subset_isConnected_sdiff_singleton hdim z
    (hi.continuous.continuousAt.preimage_mem_nhds hK : i ⁻¹' K ∈ 𝓝 z)
  have himage : i '' V ∈ 𝓝 p := hi.map_nhds_eq z ▸ image_mem_map hV
  have hsub : closure (i '' V) ⊆ K :=
    hKc.isClosed.closure_subset_iff.mpr (image_subset_iff.mpr hVK)
  refine ⟨closure (i '' V), mem_of_superset himage subset_closure,
    ⟨hKc.of_isClosed_subset isClosed_closure hsub, ?_⟩, hsub.trans hKU⟩
  have hdel : i '' V \ {p} = i '' (V \ {z}) := by
    rw [Set.image_sdiff hi.injective, image_singleton]
  have hpre : IsConnected (i '' V \ {p}) := by
    rw [hdel]
    exact hconn.image i hi.continuous.continuousOn
  apply hpre.subset_closure (sdiff_subset_sdiff_left subset_closure)
  simpa only [closure_singleton] using closure_sdiff (s := i '' V) (t := {p})

end TauCeti
