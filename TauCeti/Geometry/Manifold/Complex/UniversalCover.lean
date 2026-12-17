/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Compact
public import TauCeti.Geometry.Manifold.Complex.Topology
public import TauCeti.Geometry.Manifold.Instances.ComapMDifferentiable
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
* `TauCeti.UniversalCover.mdifferentiable_proj`: the covering projection is holomorphic.
* `TauCeti.UniversalCover.mdifferentiableAt_iff`: a map from a space charted over a complex normed
  space into the cover is holomorphic at a point exactly when it is continuous there and its
  composite with the projection is holomorphic there.
* `TauCeti.UniversalCover.mdifferentiable_iff`: the global form of the criterion.
* `TauCeti.UniversalCover.existsUnique_mdifferentiable_lifts`: a holomorphic map from a simply
  connected space charted over a complex normed space lifts to a holomorphic map into the cover,
  uniquely once the lift of one chosen basepoint is prescribed.

## Implementation notes

The connectivity instances for spaces charted over `ℂ` live in
`TauCeti.Geometry.Manifold.Complex.Topology`. For a complex manifold modelled on `𝓘(ℂ, E)` the
chart carrier is `E`, and the pulled-back charted-space instance of
`TauCeti.UniversalCover.instChartedSpace` has chart carrier `E` as well. The instances
`instChartedSpaceComplex` and `instIsManifoldComplex` supply the two topological hypotheses of the
generic construction from the complex charted-space structure, so the complex manifold structure on
the cover is found by typeclass inference for every complex model `E`, not only for `E = ℂ`.

The holomorphy statements use only the complex charted-space structures on the source and target:
no completeness or finite-dimensionality assumptions on the models are needed.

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

open Filter Set Topology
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

/-! ### The projection is holomorphic -/

/-- The covering projection of the universal cover of a space charted over a complex normed space
is holomorphic. -/
theorem mdifferentiable_proj (x₀ : M) :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) (proj : UniversalCover x₀ → M) := by
  let : LocallyPathConnectedSpace M :=
    (𝓘(ℂ, E)).locallyPathConnectedSpace_of_chartedSpace M
  let : TauCeti.SemilocallySimplyConnectedSpace M :=
    (𝓘(ℂ, E)).semilocallySimplyConnectedSpace M
  exact (isLocalDiffeomorph_proj (I := 𝓘(ℂ, E)) (n := ω) x₀).mdifferentiable (by simp)

/-! ### Holomorphic maps into the cover -/

/-- A map from a space charted over a complex normed space into the universal cover of one is
holomorphic at a point exactly when it is continuous at that point and its composite with the
projection is holomorphic there. -/
theorem mdifferentiableAt_iff {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    {A : Type*} [TopologicalSpace A] [ChartedSpace E' A] (x₀ : M)
    {f : A → UniversalCover x₀} {a : A} :
    MDifferentiableAt 𝓘(ℂ, E') 𝓘(ℂ, E) f a ↔
      ContinuousAt f a ∧ MDifferentiableAt 𝓘(ℂ, E') 𝓘(ℂ, E) (proj ∘ f) a := by
  let : LocallyPathConnectedSpace M :=
    (𝓘(ℂ, E)).locallyPathConnectedSpace_of_chartedSpace M
  let : TauCeti.SemilocallySimplyConnectedSpace M :=
    (𝓘(ℂ, E)).semilocallySimplyConnectedSpace M
  simpa only [instChartedSpaceComplex, instChartedSpace] using
    (isCoveringMap x₀).isLocalHomeomorph.mdifferentiableAt_chartedSpaceComap_iff
      (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ, E')) (f := f) (a := a)

/-- The global holomorphic criterion: a map from a space charted over a complex normed space into
the universal cover of one is holomorphic exactly when it is continuous and its composite with the
projection is holomorphic. -/
theorem mdifferentiable_iff {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    {A : Type*} [TopologicalSpace A] [ChartedSpace E' A] (x₀ : M)
    {f : A → UniversalCover x₀} :
    MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) f ↔
      Continuous f ∧ MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) (proj ∘ f) := by
  let : LocallyPathConnectedSpace M :=
    (𝓘(ℂ, E)).locallyPathConnectedSpace_of_chartedSpace M
  let : TauCeti.SemilocallySimplyConnectedSpace M :=
    (𝓘(ℂ, E)).semilocallySimplyConnectedSpace M
  simpa only [instChartedSpaceComplex, instChartedSpace] using
    (isCoveringMap x₀).isLocalHomeomorph.mdifferentiable_chartedSpaceComap_iff
      (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ, E')) (f := f)

/-- **A holomorphic map from a simply connected complex manifold lifts holomorphically once a lift
of one point is fixed.** Given a holomorphic map `f : A → M` between spaces charted over complex
normed spaces with `A` simply connected, a point `a₀ : A` and a point `e₀` of the universal cover
over `f a₀`, there is a unique holomorphic map `F : A → UniversalCover x₀` with `F a₀ = e₀` and
`proj ∘ F = f`. -/
theorem existsUnique_mdifferentiable_lifts {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℂ E'] {A : Type*} [TopologicalSpace A] [ChartedSpace E' A]
    [SimplyConnectedSpace A] (x₀ : M) {f : A → M}
    (hf : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) f) (a₀ : A) (e₀ : UniversalCover x₀)
    (he : proj e₀ = f a₀) :
    ∃! F : A → UniversalCover x₀,
      MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) F ∧ F a₀ = e₀ ∧ proj ∘ F = f := by
  let : LocallyPathConnectedSpace M :=
    (𝓘(ℂ, E)).locallyPathConnectedSpace_of_chartedSpace M
  let : TauCeti.SemilocallySimplyConnectedSpace M :=
    (𝓘(ℂ, E)).semilocallySimplyConnectedSpace M
  let : LocallyPathConnectedSpace A :=
    (𝓘(ℂ, E')).locallyPathConnectedSpace_of_chartedSpace A
  simpa only [instChartedSpaceComplex, instChartedSpace] using
    (isCoveringMap x₀).existsUnique_mdifferentiable_lifts
      (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ, E')) hf a₀ e₀ he

end UniversalCover

end TauCeti

end
