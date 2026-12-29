/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Topology.Baire.Lemmas

/-!
# Manifolds are Baire spaces

Being a Baire space is a local property (`BaireSpace.of_forall_exists_isOpen`), so a charted space
over a Baire space is a Baire space. A model with corners embeds its model space as a closed subset
of a normed space, so every manifold modelled on a complete normed space, possibly with boundary and
corners, is a Baire space. It need be neither Hausdorff nor second countable. In particular its
nonempty open subsets are not meagre (`not_isMeagre_of_isOpen`).

## Main results

* `ChartedSpace.baireSpace`: a charted space over a Baire space is a Baire space.
* `ModelWithCorners.baireSpace`: a manifold modelled on a complete normed space is a Baire space.
-/

public section

/-- A charted space over a Baire space is a Baire space. -/
theorem ChartedSpace.baireSpace (H M : Type*) [TopologicalSpace H] [BaireSpace H]
    [TopologicalSpace M] [ChartedSpace H M] : BaireSpace M :=
  .of_forall_exists_isOpen fun x ↦ ⟨(chartAt H x).source, (chartAt H x).open_source,
    mem_chart_source H x, (chartAt H x).isOpenEmbedding_restrict.baireSpace⟩

/-- A manifold modelled on a complete normed space, possibly with boundary and corners, is a Baire
space. -/
protected theorem ModelWithCorners.baireSpace {𝕜 E H : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :
    BaireSpace M := by
  have := I.isClosedEmbedding.IsCompletelyPseudoMetrizableSpace
  exact ChartedSpace.baireSpace H M
