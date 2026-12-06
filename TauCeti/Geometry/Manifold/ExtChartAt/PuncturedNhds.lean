/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

/-!
# Extended charts on punctured neighbourhoods

The extended chart at `x` maps the punctured neighbourhoods of `x` into the punctured
neighbourhoods of `extChartAt I x x` within the range of the model with corners
(`TauCeti.tendsto_extChartAt_nhdsWithin_range_sdiff_singleton`). This is the specialization of
Mathlib's `map_extChartAt_nhdsWithin` to the punctured neighbourhood `𝓝[≠] x`, stated as the
filter bound that isolation arguments use. This is the chart step of isolation arguments: a
property holding at the points of `range I` other than `extChartAt I x x` near it, such as the
non-vanishing of a coordinate expression with injective derivative within `range I`, then holds at
the points other than `x` near `x`. It refines `ModelWithCorners.tendsto_extChartAt_nhdsNE`, whose
target filter does not record the range of the model, and it needs only the Mathlib extended
charts, so isolation arguments can use it without the rest of
`TauCeti.Geometry.Manifold.ExtChartAt`.
-/

public section

open Set Filter
open scoped Topology

namespace TauCeti

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M]
  [ChartedSpace H M]

/-- The extended chart at `x` maps the punctured neighbourhoods of `x` into the punctured
neighbourhoods of `extChartAt I x x` within the range of the model with corners. -/
theorem tendsto_extChartAt_nhdsWithin_range_sdiff_singleton (x : M) :
    Tendsto (extChartAt I x) (𝓝[≠] x) (𝓝[range I \ {extChartAt I x x}] extChartAt I x x) :=
  (map_extChartAt_nhdsWithin x).le.trans <|
    nhdsWithin_mono _ fun _ hz ↦ ⟨hz.2, fun h ↦ hz.1 (h ▸ extChartAt_to_inv x)⟩

end TauCeti
