/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ImmersionDiff
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Geometry.Manifold.MFDeriv.OfCompLeft
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.LeftInverse

/-!
# Consequences of a split differential

A continuous linear left inverse of the differential makes it possible to recover the derivative
of a local section. This gives a boundary criterion even without continuity of the differential.

* `IsDiffImmersionAt.isEmbedding_mfderiv`: a split differential is a topological embedding.
* `IsDiffImmersionAt.isInteriorPoint_of_section`: a continuous local section through a point
  where the differential splits takes interior points to interior points.
* `IsLocalHomeomorph.boundarylessManifold_of_isDiffImmersionAt` and
  `IsDiffImmersionAt.completeSpace`: a local homeomorphism with split differential and image
  in the interior inherits boundarylessness from the target. Even at a single point a split
  differential transfers completeness of the model spaces.
-/

public section

open Filter
open scoped Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners 𝕜 F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {f : M → N} {x : M}

/-- The differential of an immersion is a topological embedding. -/
theorem IsDiffImmersionAt.isEmbedding_mfderiv (hf : IsDiffImmersionAt I J f x) :
    Topology.IsEmbedding (mfderiv I J f x) := by
  obtain ⟨L, hL⟩ := isDiffImmersionAt_iff.mp hf
  exact hL.isEmbedding L.continuous (mfderiv I J f x).continuous

/-- A continuous local section of a map with a split differential at the lifted point takes
interior points to interior points. Its derivative is the given left inverse, hence surjective. -/
theorem IsDiffImmersionAt.isInteriorPoint_of_section {σ : N → M} {y : N}
    (hp : IsDiffImmersionAt I J f (σ y)) (hs : ContinuousAt σ y)
    (hsec : f ∘ σ =ᶠ[𝓝 y] id) (hy : J.IsInteriorPoint y) : I.IsInteriorPoint (σ y) := by
  have hcomp := (hasMFDerivAt_id (I := J) y).congr_of_eventuallyEq hsec
  obtain ⟨L, hL⟩ := isDiffImmersionAt_iff.mp hp
  have hinv := hasMFDerivWithinAt_univ.mp (HasMFDerivWithinAt.of_comp_of_leftInverse
    hp.mdifferentiableAt.hasMFDerivAt.hasMFDerivWithinAt hs.continuousWithinAt
    hcomp.hasMFDerivWithinAt hL)
  refine hinv.mdifferentiableAt.isInteriorPoint_of_surjective_mfderiv ?_ hy
  rw [hinv.mfderiv, ContinuousLinearMap.comp_id]
  exact hL.surjective.comp (tangentSpaceCast J y (f (σ y))).surjective

/-- A local homeomorphism with split differential and image in the interior has a boundaryless
source. This uses differentiability only at each point, allowing discontinuous differentials. -/
theorem IsLocalHomeomorph.boundarylessManifold_of_isDiffImmersionAt (h : IsLocalHomeomorph f)
    (hf : ∀ z, IsDiffImmersionAt I J f z) (hint : ∀ z, J.IsInteriorPoint (f z)) :
    BoundarylessManifold I M := by
  constructor
  intro z
  obtain ⟨e, he, rfl⟩ := h z
  rw [← e.left_inv he]
  exact (hf _).isInteriorPoint_of_section (e.symm.continuousAt (e.map_source he))
    (e.eventually_right_inverse (e.map_source he)) (hint z)

/-- A split differential at one point exhibits the source model as a retract of the target
model. Thus the source model is complete if the target model is complete. -/
theorem IsDiffImmersionAt.completeSpace [CompleteSpace F] (hf : IsDiffImmersionAt I J f x) :
    CompleteSpace E :=
  ((tangentSpaceCastModel J (f x)).hasLeftInverse.comp
    ((isDiffImmersionAt_iff.mp hf).comp
      (tangentSpaceCastModel I x).symm.hasLeftInverse)).completeSpace
