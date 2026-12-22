/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.Comap.Basic
public import TauCeti.Geometry.Manifold.Immersion.Basic
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Differentiable maps through a local homeomorphism

Charts pulled back along a local homeomorphism `p : M → B` identify the differentiable structure
of `M` with that of `B`. A map into `M` is differentiable for the pulled-back charts exactly when
it is continuous and its composite with `p` is differentiable; the same cancellation property
holds for covering maps at the level of differentiable lifts. The results are stated for arbitrary
models over a normed field; in the complex case `MDifferentiable` is holomorphy. They therefore
apply to real, complex and other analytic structures.

## Main results

* `IsLocalHomeomorph.mdifferentiableAt_chartedSpaceComap_iff`: pointwise differentiability
  cancellation for maps into the source of a local homeomorphism.
* `IsLocalHomeomorph.mdifferentiable_chartedSpaceComap_iff`: global form.
* `IsCoveringMap.existsUnique_mdifferentiable_lifts`: a differentiable map from a simply
  connected, locally path-connected charted space lifts differentiably through any covering map.
-/

public section

open Set
open scoped ContDiff Manifold

namespace IsLocalHomeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M B : Type*} [TopologicalSpace M] [TopologicalSpace B] [ChartedSpace H B]
  {p : M → B} (hp : IsLocalHomeomorph p)

/-- A map into the source of a local homeomorphism is differentiable at a point for the
pulled-back charts (holomorphic for complex models) exactly when it is continuous there and its
composite with the projection is differentiable. -/
theorem mdifferentiableAt_chartedSpaceComap_iff
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {f : N → M} {a : N} :
    letI := hp.chartedSpaceComap (H := H)
    MDifferentiableAt I' I f a ↔ ContinuousAt f a ∧ MDifferentiableAt I' I (p ∘ f) a := by
  let := hp.chartedSpaceComap (H := H)
  have hloc : IsLocalDiffeomorph I I ∞ p :=
    hp.isLocalDiffeomorph_chartedSpaceComap (n := ∞)
  exact (hloc (f a)).isDiffImmersionAt (by simp) |>.mdifferentiableAt_iff_comp

/-- A map into the source of a local homeomorphism is differentiable for the pulled-back charts
(holomorphic for complex models) exactly when it is continuous and its composite with the
projection is differentiable. -/
theorem mdifferentiable_chartedSpaceComap_iff
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {f : N → M} :
    letI := hp.chartedSpaceComap (H := H)
    MDifferentiable I' I f ↔ Continuous f ∧ MDifferentiable I' I (p ∘ f) := by
  let := hp.chartedSpaceComap (H := H)
  constructor
  · intro hf
    exact ⟨continuous_iff_continuousAt.mpr fun a ↦
        (hp.mdifferentiableAt_chartedSpaceComap_iff.1 (hf a)).1,
      fun a ↦ (hp.mdifferentiableAt_chartedSpaceComap_iff.1 (hf a)).2⟩
  · rintro ⟨hcont, hf⟩ a
    exact hp.mdifferentiableAt_chartedSpaceComap_iff.2 ⟨hcont.continuousAt, hf a⟩

end IsLocalHomeomorph

namespace IsCoveringMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M B N : Type*} [TopologicalSpace M] [TopologicalSpace B] [ChartedSpace H B]
  [TopologicalSpace N] [ChartedSpace H' N]
  {p : M → B}

/-- A differentiable map from a simply connected, locally path-connected charted space into the
base of a covering map lifts uniquely to a differentiable map into the total space with the
pulled-back charts (holomorphically when the models are complex). -/
theorem existsUnique_mdifferentiable_lifts
    (hp : IsCoveringMap p) [SimplyConnectedSpace N] [LocallyPathConnectedSpace N]
    {f : N → B} (hf : MDifferentiable I' I f) (a₀ : N) (e₀ : M) (he : p e₀ = f a₀) :
    letI := hp.isLocalHomeomorph.chartedSpaceComap (H := H)
    ∃! F : N → M, MDifferentiable I' I F ∧ F a₀ = e₀ ∧ p ∘ F = f := by
  let := hp.isLocalHomeomorph.chartedSpaceComap (H := H)
  have hloc := hp.isLocalHomeomorph
  obtain ⟨F, ⟨hF₀, hFproj⟩, hFuniq⟩ :=
    hp.existsUnique_continuousMap_lifts ⟨f, hf.continuous⟩ a₀ e₀ he
  have hFmd : MDifferentiable I' I (F : N → M) := by
    rw [hloc.mdifferentiable_chartedSpaceComap_iff]
    exact ⟨F.continuous, hFproj.symm ▸ hf⟩
  refine ⟨(F : N → M), ⟨hFmd, hF₀, hFproj⟩, fun G hG ↦ ?_⟩
  have hGc : Continuous G := hG.1.continuous
  exact congrArg (fun (g : C(N, M)) ↦ (g : N → M))
    (hFuniq ⟨G, hGc⟩ ⟨hG.2.1, hG.2.2⟩)

end IsCoveringMap

end
