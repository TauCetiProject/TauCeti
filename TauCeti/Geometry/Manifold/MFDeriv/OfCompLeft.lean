/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# Recovering a manifold derivative from a composite

Let `φ : N → N'` have derivative `φ'` at `f x` within `f '' s`, and let `L` be a continuous linear
left inverse of `φ'`. If `f` is continuous at `x` within `s` and `φ ∘ f` has derivative `h'` there,
then `f` has derivative `L ∘ h'` there. This is the manifold version of Mathlib's
`HasFDerivWithinAt.of_comp_of_leftInverse`, the easy half of the inverse function theorem, to which
it reduces in the extended charts at `x`, `f x` and `φ (f x)`. The restriction to the image
allows one-sided derivatives, for example that of absolute value at zero on the nonnegative ray.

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
    (hφ : HasMFDerivWithinAt J J' φ (f '' s) (f x) φ') (hf : ContinuousWithinAt f s x) :
    Tendsto (writtenInExtChartAt I J x f)
      (𝓝[(extChartAt I x).symm ⁻¹' s ∩ range I] extChartAt I x x)
      (𝓝[(extChartAt J (f x)).symm ⁻¹' (f '' s) ∩ range J]
        writtenInExtChartAt I J x f (extChartAt I x x)) ∧
    HasFDerivWithinAt (writtenInExtChartAt J J' (f x) φ)
      (tangentSpaceCastModel J' (φ (f x)) ∘L φ' ∘L (tangentSpaceCastModel J (f x)).symm)
      ((extChartAt J (f x)).symm ⁻¹' (f '' s) ∩ range J)
      (writtenInExtChartAt I J x f (extChartAt I x x)) := by
  rw [writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x)]
  exact ⟨Tendsto.comp (map_extChartAt_nhdsWithin (I := J) (f x)).le
    (hf.tendsto_nhdsWithin_image.comp (map_extChartAt_symm_nhdsWithin (I := I) x).le), hφ.2⟩

/-- **Lifting a derivative through a map whose differential has a continuous linear left
inverse.** Suppose `φ` has derivative `φ'` at `f x` within `f '' s`, and `L` is a continuous linear
left inverse of `φ'`. If `f` is continuous at `x` within `s` and `φ ∘ f` has derivative `h'` there,
then `f` has derivative `L ∘ h'` there. This is the manifold version of
`HasFDerivWithinAt.of_comp_of_leftInverse`. -/
theorem HasMFDerivWithinAt.of_comp_of_leftInverse
    {φ' : TangentSpace J (f x) →L[𝕜] TangentSpace J' (φ (f x))}
    {h' : TangentSpace I x →L[𝕜] TangentSpace J' (φ (f x))}
    {L : TangentSpace J' (φ (f x)) →L[𝕜] TangentSpace J (f x)}
    (hφ : HasMFDerivWithinAt J J' φ (f '' s) (f x) φ') (hf : ContinuousWithinAt f s x)
    (hh : HasMFDerivWithinAt I J' (φ ∘ f) s x h') (hL : LeftInverse L φ') :
    HasMFDerivWithinAt I J f s x (L ∘L h') := by
  -- Adding `x` to `s` changes none of the statements.
  rw [← continuousWithinAt_insert_self] at hf
  rw [← hasMFDerivWithinAt_insert (y := f x), ← image_insert_eq] at hφ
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

/-- If the differential of `φ` at `f x` within `f '' s` is a topological embedding, a continuous
lift `f` has derivative `f'` whenever the derivative of the composite is `φ' ∘L f'`. This is the
manifold version of `HasFDerivWithinAt.of_comp_of_isEmbedding`. -/
theorem HasMFDerivWithinAt.of_comp_of_isEmbedding
    {φ' : TangentSpace J (f x) →L[𝕜] TangentSpace J' (φ (f x))}
    {f' : TangentSpace I x →L[𝕜] TangentSpace J (f x)}
    (hφ : HasMFDerivWithinAt J J' φ (f '' s) (f x) φ') (hf : ContinuousWithinAt f s x)
    (he : Topology.IsEmbedding φ')
    (hh : HasMFDerivWithinAt I J' (φ ∘ f) s x (φ' ∘L f')) :
    HasMFDerivWithinAt I J f s x f' := by
  -- Adding `x` to `s` changes none of the statements.
  rw [← continuousWithinAt_insert_self] at hf
  rw [← hasMFDerivWithinAt_insert (y := f x), ← image_insert_eq] at hφ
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
