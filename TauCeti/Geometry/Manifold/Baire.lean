/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Manifolds are Baire spaces

Being a Baire space is a local property, so a charted space over a Baire space is a Baire space. A
model with corners embeds its model space as a closed subset of a normed space, so every manifold
modelled on a complete normed space, possibly with boundary and corners, is a Baire space. It need
be neither Hausdorff nor second countable. In particular its nonempty open subsets are not meagre
(`not_isMeagre_of_isOpen`).

## Main results

* `ChartedSpace.baireSpace`: a charted space over a Baire space is a Baire space.
* `ModelWithCorners.baireSpace`: a manifold modelled on a complete normed space is a Baire space.
-/

public section

open Set Topology

/-- A charted space over a Baire space is a Baire space. -/
theorem ChartedSpace.baireSpace (H M : Type*) [TopologicalSpace H] [BaireSpace H]
    [TopologicalSpace M] [ChartedSpace H M] : BaireSpace M := by
  refine ⟨fun f hf hfd ↦ dense_iff_inter_open.2 fun U hU ⟨x, hx⟩ ↦ ?_⟩
  -- The source of the chart at `x` is a Baire space, so `⋂ n, f n` is dense in it.
  have hs := (chartAt H x).open_source
  have : BaireSpace (chartAt H x).source := (chartAt H x).isOpenEmbedding_restrict.baireSpace
  obtain ⟨y, hyU, hy⟩ := (dense_iInter_of_isOpen_nat
    (fun n ↦ (hf n).preimage continuous_subtypeVal)
    (fun n ↦ (hfd n).preimage hs.isOpenMap_subtypeVal)).inter_open_nonempty _
      (hU.preimage continuous_subtypeVal) ⟨⟨x, mem_chart_source H x⟩, hx⟩
  exact ⟨y, hyU, mem_iInter.2 fun n ↦ mem_iInter.1 hy n⟩

/-- A manifold modelled on a complete normed space, possibly with boundary and corners, is a Baire
space. -/
protected theorem ModelWithCorners.baireSpace {𝕜 E H : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :
    BaireSpace M := by
  have := I.isClosedEmbedding.IsCompletelyPseudoMetrizableSpace
  exact ChartedSpace.baireSpace H M
