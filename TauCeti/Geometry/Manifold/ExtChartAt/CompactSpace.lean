/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ExtChartAt

/-!
# A manifold with a compact chart atlas is compact

A compact chart atlas `A : TauCeti.CompactChartAtlas I M` covers `M` by the images of its finitely
many compact pieces under the inverse charts, so `M` is compact
(`TauCeti.CompactChartAtlas.compactSpace`). This is the converse of
`TauCeti.CompactChartAtlas.instNonempty`, which builds a compact chart atlas on a compact manifold
modelled on a locally compact space. No smoothness, Hausdorffness or boundarylessness assumption is
needed.

## Main results

* `TauCeti.CompactChartAtlas.compactSpace`: a manifold with a compact chart atlas is compact.
-/

public section

open Set

namespace TauCeti

/-- A manifold with a compact chart atlas is compact: it is the union of the images of the finitely
many compact pieces under the inverse charts. -/
theorem CompactChartAtlas.compactSpace {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    [TopologicalSpace M] [ChartedSpace H M] (A : CompactChartAtlas I M) : CompactSpace M := by
  refine ⟨(isCompact_iUnion fun i ↦ (A.piece i).isCompact.image
    (continuousOn_extChartAt_symm (A.center i)).domRestrict).of_isClosed_subset isClosed_univ
      fun y _ ↦ ?_⟩
  obtain ⟨i, hy, hyi⟩ := A.piece_cover y
  exact mem_iUnion.2 ⟨i, _, hyi, (extChartAt I (A.center i)).left_inv hy⟩

end TauCeti
