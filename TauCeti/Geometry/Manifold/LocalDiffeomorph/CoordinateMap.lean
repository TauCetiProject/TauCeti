/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Coordinate maps through a partial diffeomorphism at a point

A map `u` from a normed space into a manifold `M`, read through a `Cⁿ` partial diffeomorphism
`Φ : M → F` into a normed space, has the coordinate map `Φ ∘ u`. Where `u` is `Cᵏ` within a set at
a point mapped into the source of `Φ`, with `k ≤ n`, so is `Φ ∘ u`. This is the pointwise form of
`PartialDiffeomorph.contDiffOn_comp_of_contMDiffOn`, which needs all of the set to be mapped into
the source of `Φ`. The pointwise form is the one used on a curve `c : ℝ → M` that is `Cᵏ` on
`[0, 1]` but lies in the source of a chart only near the time considered.

## Main results

* `PartialDiffeomorph.contDiffWithinAt_comp_of_contMDiffWithinAt`: the coordinate map `Φ ∘ u` of a
  map `u` which is `Cᵏ` within a set at a point of the source of `Φ` is `Cᵏ` within that set at
  that point, for `k ≤ n`.
-/

public section

open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞}

namespace PartialDiffeomorph

/-- **The coordinate map in a chart is `Cᵏ` at a point.** The coordinate map `Φ ∘ u` of a map `u`
from a normed space, `Cᵏ` within `U` at a point `z` that `u` sends into the source of a `Cⁿ` partial
diffeomorphism `Φ` into a normed space, is `Cᵏ` within `U` at `z` when `k ≤ n`. -/
theorem contDiffWithinAt_comp_of_contMDiffWithinAt {k : WithTop ℕ∞}
    (Φ : PartialDiffeomorph I 𝓘(𝕜, F) M F n) (hk : k ≤ n) {u : G → M} {U : Set G} {z : G}
    (hu : ContMDiffWithinAt 𝓘(𝕜, G) I k u U z) (hz : u z ∈ Φ.source) :
    ContDiffWithinAt 𝕜 k (Φ ∘ u) U z :=
  contMDiffWithinAt_iff_contDiffWithinAt.1 <|
    ((Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hz)).of_le hk).comp_contMDiffWithinAt z hu

end PartialDiffeomorph
