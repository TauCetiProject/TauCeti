/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Countable
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.Instances.UniversalCover
public import TauCeti.Geometry.Manifold.Topology

/-!
# The complex atlas on the native universal cover

The native based-path universal cover `TauCeti.UniversalCover x₀` of a complex manifold `M` is
itself a complex manifold modelled on the same space, with the charts of `M` pulled back along the
covering projection `proj : UniversalCover x₀ → M`. This is the complex counterpart of the pulled
back `C^n` structure of `TauCeti.Geometry.Manifold.Instances.UniversalCover`; both structures use
the same pulled-back charted space, so the real and complex manifolds on the cover are compatible.

## Main results

* `TauCeti.ComplexManifold.instLocallyPathConnectedSpace` and
  `TauCeti.ComplexManifold.instSemilocallySimplyConnectedSpace`: a complex manifold is locally
  path-connected and semilocally simply connected.
* `TauCeti.UniversalCover.instChartedSpaceComplex` and
  `TauCeti.UniversalCover.instIsManifoldComplex`: the universal cover of a complex manifold
  modelled on a complex normed space `E` is a complex manifold over the same model, with the
  charts pulled back from the base. These are the complex instances of
  `TauCeti.UniversalCover.instChartedSpace` and `TauCeti.UniversalCover.instIsManifold`.
* `TauCeti.UniversalCover.isManifold_real`: the same pulled-back charts make the cover a real
  manifold; this is the real structure of the universal cover also used by
  `TauCeti.Geometry.Manifold.Riemannian.Covering.Universal`.
* `TauCeti.UniversalCover.mdifferentiable_proj`: the covering projection is holomorphic.
* `TauCeti.UniversalCover.isLocalBiholomorph_proj`: the covering projection is a local
  biholomorphism, that is, it is holomorphic and a local diffeomorphism of class `C^ω`.
* `TauCeti.UniversalCover.mdifferentiable_iff`: a map into the cover is holomorphic exactly when it
  is continuous and its composite with the projection is holomorphic.
* `TauCeti.UniversalCover.existsUnique_mdifferentiable_lifts`: a holomorphic map from a simply
  connected complex manifold lifts uniquely to a holomorphic map into the cover.
* `TauCeti.UniversalCover.instNoncompactSpace`: the universal cover of a preconnected noncompact
  space is noncompact.

## Implementation notes

For a complex manifold modelled on `𝓘(ℂ, E)` the chart carrier is `E`, and the pulled-back
charted-space instance of `TauCeti.UniversalCover.instChartedSpace` has chart carrier `E` as well.
The instances `instChartedSpaceComplex` and `instIsManifoldComplex` supply the two topological
hypotheses of the generic construction from the complex charted-space structure, so the complex
manifold structure on the cover is found by typeclass inference for every complex model `E`, not
only for `E = ℂ`. For `E = ℂ` the instances of `TauCeti.ComplexManifold` make the local
path-connectedness and semilocal simple connectedness of the base automatic as well.

The model `E` of the target only needs `[CompleteSpace E]` in
`TauCeti.UniversalCover.mdifferentiable_iff` and the lifting theorem; a finite-dimensional complex
normed space is complete by `FiniteDimensional.completeSpace`.
-/

public section

open Filter Set Topology
open scoped ContDiff Manifold

namespace TauCeti

namespace ComplexManifold

/-- A complex manifold modelled on `ℂ` is locally path-connected. This is the instance form of
`ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace`. -/
instance (priority := low) instLocallyPathConnectedSpace {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] : LocallyPathConnectedSpace M :=
  (𝓘(ℂ, ℂ)).locallyPathConnectedSpace_of_chartedSpace M

/-- A complex manifold modelled on `ℂ` is semilocally simply connected. This is the instance form
of `ModelWithCorners.semilocallySimplyConnectedSpace`. -/
instance (priority := low) instSemilocallySimplyConnectedSpace {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] : TauCeti.SemilocallySimplyConnectedSpace M :=
  (𝓘(ℂ, ℂ)).semilocallySimplyConnectedSpace M

end ComplexManifold

namespace UniversalCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-! ### The complex structure on the cover -/

/-- The universal cover of a complex manifold modelled on a complex normed space `E` carries the
charts of the base pulled back along the covering projection. This is the complex specialization of
`TauCeti.UniversalCover.instChartedSpace`; the two topological hypotheses of the generic instance
are derived from the complex charted-space structure. -/
noncomputable instance (priority := 1100) instChartedSpaceComplex (x₀ : M) :
    ChartedSpace E (UniversalCover x₀) := by
  letI : LocallyPathConnectedSpace M :=
    (𝓘(ℂ, E)).locallyPathConnectedSpace_of_chartedSpace M
  letI : TauCeti.SemilocallySimplyConnectedSpace M :=
    (𝓘(ℂ, E)).semilocallySimplyConnectedSpace M
  exact (isCoveringMap x₀).isLocalHomeomorph.chartedSpaceComap

/-- The universal cover of a `C^n` complex manifold modelled on a complex normed space `E` is a
`C^n` complex manifold modelled on `E`. This is the complex specialization of
`TauCeti.UniversalCover.instIsManifold`. -/
instance (priority := 1100) instIsManifoldComplex {n : ℕ∞ω} [IsManifold 𝓘(ℂ, E) n M]
    (x₀ : M) : IsManifold 𝓘(ℂ, E) n (UniversalCover x₀) := by
  let : LocallyPathConnectedSpace M :=
    (𝓘(ℂ, E)).locallyPathConnectedSpace_of_chartedSpace M
  let : TauCeti.SemilocallySimplyConnectedSpace M :=
    (𝓘(ℂ, E)).semilocallySimplyConnectedSpace M
  let : ChartedSpace E (UniversalCover x₀) := instChartedSpaceComplex x₀
  exact instIsManifold x₀

/-- Restricting scalars, the complex manifold structure on the universal cover is the real
manifold structure of `TauCeti.Geometry.Manifold.Riemannian.Covering.Universal`; both are given
by the same pulled-back charts. -/
theorem isManifold_real {n : ℕ∞ω} [IsManifold 𝓘(ℂ, E) n M] (x₀ : M) :
    IsManifold 𝓘(ℝ, E) n (UniversalCover x₀) :=
  (inferInstance : IsManifold 𝓘(ℂ, E) n (UniversalCover x₀)).restrictScalars ℝ

/-! ### The projection is holomorphic -/

/-- The covering projection of the universal cover of a complex manifold is holomorphic. -/
theorem mdifferentiable_proj (x₀ : M) :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) (proj : UniversalCover x₀ → M) := by
  let : LocallyPathConnectedSpace M :=
    (𝓘(ℂ, E)).locallyPathConnectedSpace_of_chartedSpace M
  let : TauCeti.SemilocallySimplyConnectedSpace M :=
    (𝓘(ℂ, E)).semilocallySimplyConnectedSpace M
  exact (isLocalDiffeomorph_proj (I := 𝓘(ℂ, E)) (n := 1) x₀).contMDiff.mdifferentiable
    one_ne_zero

/-- **The covering projection is a local biholomorphism.** The projection of the universal cover
of a complex manifold is holomorphic and a local diffeomorphism of complex-analytic regularity
`C^ω`; this conjunction is the complex-analytic form of a local biholomorphism. -/
theorem isLocalBiholomorph_proj (x₀ : M) :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) (proj : UniversalCover x₀ → M) ∧
      IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ω (proj : UniversalCover x₀ → M) := by
  let : LocallyPathConnectedSpace M :=
    (𝓘(ℂ, E)).locallyPathConnectedSpace_of_chartedSpace M
  let : TauCeti.SemilocallySimplyConnectedSpace M :=
    (𝓘(ℂ, E)).semilocallySimplyConnectedSpace M
  exact ⟨mdifferentiable_proj x₀, isLocalDiffeomorph_proj (I := 𝓘(ℂ, E)) (n := ω) x₀⟩

/-! ### Holomorphic maps into the cover -/

/-- A map from a complex manifold into the universal cover of a complex manifold is holomorphic
exactly when it is continuous and its composite with the projection is holomorphic. -/
theorem mdifferentiable_iff [CompleteSpace E] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] {A : Type*} [TopologicalSpace A]
    [ChartedSpace E' A] [IsManifold 𝓘(ℂ, E') 1 A] [IsManifold 𝓘(ℂ, E) 1 M] (x₀ : M)
    {f : A → UniversalCover x₀} :
    MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) f ↔
      Continuous f ∧ MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) (proj ∘ f) := by
  let : LocallyPathConnectedSpace M :=
    (𝓘(ℂ, E)).locallyPathConnectedSpace_of_chartedSpace M
  let : TauCeti.SemilocallySimplyConnectedSpace M :=
    (𝓘(ℂ, E)).semilocallySimplyConnectedSpace M
  rw [← contMDiff_iff_mdifferentiable (n := 1) (f := f) one_ne_zero,
    TauCeti.UniversalCover.contMDiff_iff,
    contMDiff_iff_mdifferentiable (n := 1) (f := proj ∘ f) one_ne_zero]

/-- **A holomorphic map from a simply connected complex manifold lifts holomorphically.** Given a
holomorphic map `f : A → M` from a simply connected complex manifold, a point `a₀ : A` and a
point `e₀` of the universal cover over `f a₀`, there is a unique holomorphic map
`F : A → UniversalCover x₀` with `F a₀ = e₀` and `proj ∘ F = f`. -/
theorem existsUnique_mdifferentiable_lifts [CompleteSpace E] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] {A : Type*}
    [TopologicalSpace A] [ChartedSpace E' A] [IsManifold 𝓘(ℂ, E') 1 A]
    [SimplyConnectedSpace A] [IsManifold 𝓘(ℂ, E) 1 M] (x₀ : M) {f : A → M}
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
  obtain ⟨F, ⟨hF₀, hFproj⟩, hFuniq⟩ :=
    existsUnique_continuousMap_lifts x₀ ⟨f, hf.continuous⟩ a₀ e₀ he
  have hFmd : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) (F : A → UniversalCover x₀) := by
    rw [mdifferentiable_iff x₀]
    exact ⟨F.continuous, hFproj.symm ▸ hf⟩
  refine ⟨(F : A → UniversalCover x₀), ⟨hFmd, hF₀, hFproj⟩, fun G hG ↦ ?_⟩
  have hGc : Continuous G := hG.1.continuous
  exact congrArg (fun (g : C(A, UniversalCover x₀)) ↦ (g : A → UniversalCover x₀))
    (hFuniq ⟨G, hGc⟩ ⟨hG.2.1, hG.2.2⟩)

/-! ### Noncompactness -/

/-- **Noncompactness of the universal cover.** The universal cover of a preconnected noncompact
space is noncompact: the projection is surjective and continuous, so a compact universal cover
would have compact image. -/
instance instNoncompactSpace {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    [PreconnectedSpace X] [NoncompactSpace X]
    (x₀ : X) : NoncompactSpace (UniversalCover x₀) := by
  refine ⟨fun hcomp ↦ ?_⟩
  have hXcomp : IsCompact (Set.univ : Set X) := by
    have h := hcomp.image (continuous_proj x₀)
    simpa [Set.range_eq_univ.mpr (proj_surjective_of_preconnectedSpace x₀)] using h
  exact noncompact_univ X hXcomp

end UniversalCover

end TauCeti

end
