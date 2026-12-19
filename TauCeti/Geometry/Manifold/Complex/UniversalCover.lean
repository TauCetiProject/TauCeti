/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Topology
public import TauCeti.Geometry.Manifold.Instances.UniversalCover

/-!
# The complex atlas on the native universal cover

The native based-path universal cover `TauCeti.UniversalCover x₀` of a complex manifold `M` is
itself a complex manifold modelled on the same space, with the charts of `M` pulled back along the
covering projection `proj : UniversalCover x₀ → M`. This is the complex counterpart of the pulled
back `C^n` structure of `TauCeti.Geometry.Manifold.Instances.UniversalCover`; both structures use
the same pulled-back charted space, so the real and complex manifolds on the cover are compatible.

## Main results

* `TauCeti.UniversalCover.instChartedSpaceComplex` and
  `TauCeti.UniversalCover.instIsManifoldComplex`: the universal cover of a space charted over a
  complex normed space `E` carries the pulled-back complex chart, and the cover of a complex
  manifold modelled on `E` is a complex manifold over the same model. These are the complex
  instances of `TauCeti.UniversalCover.instChartedSpace` and
  `TauCeti.UniversalCover.instIsManifold`.

The general holomorphic projection, pointwise/global holomorphy criteria and holomorphic lifting
for the universal cover over arbitrary models live in
`TauCeti.Geometry.Manifold.Instances.UniversalCover` (`mdifferentiable_proj`,
`mdifferentiableAt_iff`, `mdifferentiable_iff`, `existsUnique_mdifferentiable_lifts`), next to
the generic `C^n` API. This file supplies only the complex instance plumbing.

## Implementation notes

The connectivity instances for spaces charted over `ℂ` live in
`TauCeti.Geometry.Manifold.Complex.Topology`. For a complex manifold modelled on `𝓘(ℂ, E)` the
chart carrier is `E`, and the pulled-back charted-space instance of
`TauCeti.UniversalCover.instChartedSpace` has chart carrier `E` as well. The instances
`instChartedSpaceComplex` and `instIsManifoldComplex` supply the two topological hypotheses of the
generic construction from the complex charted-space structure, so the complex manifold structure on
the cover is found by typeclass inference for every complex model `E`, not only for `E = ℂ`.

The projection is a local biholomorphism in the sense used here because it is holomorphic
(`mdifferentiable_proj`) and a local diffeomorphism of class `C^ω`
(`TauCeti.UniversalCover.isLocalDiffeomorph_proj` at the model `𝓘(ℂ, E)` and order `ω`); no
separate declaration is needed. The real manifold structure on the cover is the same pulled-back
charted space, and restricting scalars via `IsManifold.restrictScalars` gives the real structure
used in `TauCeti.Geometry.Manifold.Riemannian.Covering.Universal`.

The general noncompactness results for the universal cover are
`TauCeti.UniversalCover.noncompactSpace_of_pathConnectedSpace` (under path-connectedness and
noncompactness of the base) and its locally path-connected preconnected instance
`TauCeti.UniversalCover.instNoncompactSpace`, both in
`TauCeti.AlgebraicTopology.UniversalCover.Compact`.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

namespace UniversalCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-! ### The complex structure on the cover -/

/-- The universal cover of a space charted over a complex normed space `E` carries the charts of the
base pulled back along the covering projection. This is the complex specialization of
`TauCeti.UniversalCover.instChartedSpace`; the two topological hypotheses of the generic instance
are derived from the complex charted-space structure. -/
noncomputable instance (priority := 1100) instChartedSpaceComplex (x₀ : M) :
    ChartedSpace E (UniversalCover x₀) := by
  letI : LocallyPathConnectedSpace M :=
    (𝓘(ℂ, E)).locallyPathConnectedSpace_of_chartedSpace M
  letI : TauCeti.SemilocallySimplyConnectedSpace M :=
    (𝓘(ℂ, E)).semilocallySimplyConnectedSpace M
  exact instChartedSpace x₀

/-- The universal cover of a `C^n` complex manifold modelled on a complex normed space `E` is a
`C^n` complex manifold modelled on `E`. This is the complex specialization of
`TauCeti.UniversalCover.instIsManifold`. -/
instance (priority := 1100) instIsManifoldComplex {n : ℕ∞ω} [IsManifold 𝓘(ℂ, E) n M]
    (x₀ : M) : IsManifold 𝓘(ℂ, E) n (UniversalCover x₀) := by
  let : LocallyPathConnectedSpace M :=
    (𝓘(ℂ, E)).locallyPathConnectedSpace_of_chartedSpace M
  let : TauCeti.SemilocallySimplyConnectedSpace M :=
    (𝓘(ℂ, E)).semilocallySimplyConnectedSpace M
  exact instIsManifold x₀

end UniversalCover

end TauCeti

end
