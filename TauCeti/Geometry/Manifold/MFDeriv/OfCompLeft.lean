/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ImmersionDiff
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.LeftInverse

/-!
# Recovering a manifold derivative from a composite

Let `φ : N → N'` have derivative `φ'` at `f x`, and let `L` be a continuous linear left inverse of
`φ'`. If `f` is continuous at `x` within `s` and `φ ∘ f` has derivative `h'` at `x` within `s`,
then `f` has derivative `L ∘ h'` at `x` within `s`. This is the manifold version of Mathlib's
`HasFDerivWithinAt.of_comp_of_leftInverse`, the easy half of the inverse function theorem, to which
it reduces in the extended charts at `x`, `f x` and `φ (f x)`. Only the derivative of `φ` at the
single point `f x` is used.

If a candidate derivative `f'` is known and the derivative of the composite is `φ' ∘L f'`, a
topological embedding `φ'` suffices. The range of `φ'` need not be complemented.

Continuity of `f` cannot be dropped: without it, `f` could jump between points with the same
image under `φ`.

## Main results

* `HasMFDerivWithinAt.of_comp_of_leftInverse`: a map that is continuous at `x` within `s` has
  derivative `L ∘ h'` there, if its composite with `φ` has derivative `h'` and `L` is a continuous
  linear left inverse of the derivative of `φ` at the image point.
* `HasMFDerivWithinAt.of_comp_of_isEmbedding`: the variant for a prescribed derivative and
  a topologically embedded differential.
* `IsDiffImmersionAt.isInteriorPoint_of_section`: a continuous local section through a point
  where the differential splits takes interior points to interior points.
* `IsLocalHomeomorph.boundarylessManifold_of_isDiffImmersionAt` and
  `IsDiffImmersionAt.completeSpace`: a local homeomorphism with split differential and image
  in the interior inherits boundarylessness from the target. Even at a single point a split
  differential transfers completeness of the model spaces.
-/

public section

open Function Filter Set
open scoped Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners 𝕜 F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] {G' : Type*} [TopologicalSpace G']
  {J' : ModelWithCorners 𝕜 F' G'} {N' : Type*} [TopologicalSpace N'] [ChartedSpace G' N']
  {f : M → N} {φ : N → N'} {s : Set M} {x : M}

-- Read both maps in extended charts, with the outer derivative based at the value of the
-- inner map in coordinates. These are the common inputs to the two calculus rules below.
private theorem comp_in_charts
    {φ' : TangentSpace J (f x) →L[𝕜] TangentSpace J' (φ (f x))}
    (hφ : HasMFDerivAt J J' φ (f x) φ') (hf : ContinuousWithinAt f s x) :
    Tendsto (writtenInExtChartAt I J x f)
      (𝓝[(extChartAt I x).symm ⁻¹' s ∩ range I] extChartAt I x x)
      (𝓝[range J] writtenInExtChartAt I J x f (extChartAt I x x)) ∧
    HasFDerivWithinAt (writtenInExtChartAt J J' (f x) φ)
      (tangentSpaceCastModel J' (φ (f x)) ∘L φ' ∘L (tangentSpaceCastModel J (f x)).symm)
      (range J) (writtenInExtChartAt I J x f (extChartAt I x x)) := by
  rw [writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x)]
  exact ⟨Tendsto.comp (map_extChartAt_nhds (I := J) (f x)).le
    (hf.tendsto.comp (map_extChartAt_symm_nhdsWithin (I := I) x).le), hφ.2⟩

/-- **Lifting a derivative through a map whose differential has a continuous linear left
inverse.** If `φ` has derivative `φ'` at `f x`, `L` is a continuous linear left inverse of `φ'`,
`f` is continuous at `x` within `s`, and `φ ∘ f` has derivative `h'` at `x` within `s`, then `f` has
derivative `L ∘ h'` at `x` within `s`. This is the manifold version of
`HasFDerivWithinAt.of_comp_of_leftInverse`. -/
theorem HasMFDerivWithinAt.of_comp_of_leftInverse
    {φ' : TangentSpace J (f x) →L[𝕜] TangentSpace J' (φ (f x))}
    {h' : TangentSpace I x →L[𝕜] TangentSpace J' (φ (f x))}
    {L : TangentSpace J' (φ (f x)) →L[𝕜] TangentSpace J (f x)}
    (hφ : HasMFDerivAt J J' φ (f x) φ') (hf : ContinuousWithinAt f s x)
    (hh : HasMFDerivWithinAt I J' (φ ∘ f) s x h') (hL : LeftInverse L φ') :
    HasMFDerivWithinAt I J f s x (L ∘L h') := by
  -- Adding `x` to `s` changes none of the statements.
  rw [← continuousWithinAt_insert_self] at hf
  refine HasMFDerivWithinAt.of_insert (y := x) ⟨hf, ?_⟩
  obtain ⟨hst, hφ'⟩ := comp_in_charts (I := I) hφ hf
  -- The left inverse of `φ'`, read through the identifications of tangent spaces with models.
  have hL' : LeftInverse
      ((tangentSpaceCastModel J (f x)).toContinuousLinearMap ∘L L ∘L
        (tangentSpaceCastModel J' (φ (f x))).symm.toContinuousLinearMap)
      ((tangentSpaceCastModel J' (φ (f x))).toContinuousLinearMap ∘L φ' ∘L
        (tangentSpaceCastModel J (f x)).symm.toContinuousLinearMap) := fun y ↦ by
    simp [hL _]
  refine (hφ'.of_comp_of_leftInverse hst hh.insert.2 (writtenInExtChartAt_comp hf).symm hL'
    ⟨by simp, mem_range_self _⟩).congr_fderiv ?_
  ext y
  simp

/-- If the differential of `φ` at `f x` is a topological embedding, a continuous lift `f` has
derivative `f'` whenever the derivative of the composite is `φ' ∘L f'`. This is the manifold
version of `HasFDerivWithinAt.of_comp_of_isEmbedding`. -/
theorem HasMFDerivWithinAt.of_comp_of_isEmbedding
    {φ' : TangentSpace J (f x) →L[𝕜] TangentSpace J' (φ (f x))}
    {f' : TangentSpace I x →L[𝕜] TangentSpace J (f x)}
    (hφ : HasMFDerivAt J J' φ (f x) φ') (hf : ContinuousWithinAt f s x)
    (he : Topology.IsEmbedding φ')
    (hh : HasMFDerivWithinAt I J' (φ ∘ f) s x (φ' ∘L f')) :
    HasMFDerivWithinAt I J f s x f' := by
  -- Adding `x` to `s` changes none of the statements.
  rw [← continuousWithinAt_insert_self] at hf
  refine HasMFDerivWithinAt.of_insert (y := x) ⟨hf, ?_⟩
  obtain ⟨hst, hφ'⟩ := comp_in_charts (I := I) hφ hf
  have he' : Topology.IsEmbedding
      ((tangentSpaceCastModel J' (φ (f x))).toContinuousLinearMap ∘L φ' ∘L
        (tangentSpaceCastModel J (f x)).symm.toContinuousLinearMap) :=
    (tangentSpaceCastModel J' (φ (f x))).toHomeomorph.isEmbedding.comp
      (he.comp (tangentSpaceCastModel J (f x)).symm.toHomeomorph.isEmbedding)
  refine hφ'.of_comp_of_isEmbedding hst he' ?_ (writtenInExtChartAt_comp hf).symm
    ⟨by simp, mem_range_self _⟩
  refine hh.insert.2.congr_fderiv ?_
  ext y
  simp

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
    hp.mdifferentiableAt.hasMFDerivAt hs.continuousWithinAt hcomp.hasMFDerivWithinAt hL)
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
