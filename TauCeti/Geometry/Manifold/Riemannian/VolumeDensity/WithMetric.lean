/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.Basic
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# The Riemannian volume of a metric-indexed copy

The copy `TauCeti.WithMetric g` of a manifold `M` carries the metric `g` as its
`RiemannianBundle` instance, and the tautological map `ofWithMetric : WithMetric g → M` is an
isometry onto `M` with `g` installed as its fibre metric. By the isometry invariance of the
Riemannian volume, this map carries the volume of the copy to the volume of `(M, g)`, so integrals
against the volume of `WithMetric g` are integrals against the volume of `g` on `M` itself.

This lets results proved for the installed metric of a manifold, such as the divergence theorem
and Green's identities, be applied to the volumes of the copies, which are used to compare two
metrics on `M` without installing both on the same carrier.

For an equal-dimensional `C¹` immersion, the volume of the image of a measurable set on which
the map is injective equals the volume of that set for the pullback metric.

## Main results

* `TauCeti.WithMetric.measurePreserving_ofWithMetric`: `ofWithMetric` carries the volume of
  `WithMetric g` to the volume of `M` with `g` installed.
* `TauCeti.WithMetric.isPositiveDensityMeasure_map_ofWithMetric`: the volume of `WithMetric g`,
  transported to `M`, is a positive continuous density measure.
* `TauCeti.WithMetric.integral_comp_ofWithMetric`: `∫ φ ∘ ofWithMetric` against the volume of
  `WithMetric g` is `∫ φ` against the volume of `g` on `M`.
* `TauCeti.riemannianVolume_image_eq_pullback`: image volume under an equal-dimensional immersion
  that is injective on the measurable set equals its pullback-metric volume.

## References

* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace Manifold

noncomputable section

namespace TauCeti.WithMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))

/-- **The volume of a metric-indexed copy.** The tautological map `ofWithMetric` carries the
Riemannian volume of `WithMetric g` to the Riemannian volume of `M` with `g` installed as its
fibre metric. -/
theorem measurePreserving_ofWithMetric :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
    MeasurePreserving (ofWithMetric : WithMetric g → M) (riemannianVolume I (WithMetric g))
      (riemannianVolume I M) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  have h := (homeomorph g).measurePreserving_riemannianVolume (I := I) (I' := I) ?_
  · rwa [coe_homeomorph] at h
  · intro x v w
    rw [coe_homeomorph]
    exact (inner_def x v w).symm

/-- The volume of a metric `g`, transported from the copy of `M` carrying `g` to `M`, is a positive
continuous density measure. -/
theorem isPositiveDensityMeasure_map_ofWithMetric [MeasurableSpace E] [BorelSpace E] :
    IsPositiveDensityMeasure I ((riemannianVolume I (WithMetric g)).map ofWithMetric) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  rw [(measurePreserving_ofWithMetric g).map_eq]
  exact isPositiveDensityMeasure_riemannianVolume

/-- Integration against the volume of the metric-indexed copy `WithMetric g` is integration
against the volume of `g` on `M`: `∫ φ ∘ ofWithMetric dV_{WithMetric g} = ∫ φ dV_g`. -/
theorem integral_comp_ofWithMetric {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : M → F) :
    ∫ x, φ x.ofWithMetric ∂riemannianVolume I (WithMetric g) =
      (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
        instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
      ∫ x, φ x ∂riemannianVolume I M) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  have hemb : MeasurableEmbedding (ofWithMetric : WithMetric g → M) := by
    simpa only [coe_homeomorph] using (homeomorph g).measurableEmbedding
  exact (measurePreserving_ofWithMetric g).integral_comp hemb φ

end TauCeti.WithMetric

namespace TauCeti

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J 1 N]
  [MeasurableSpace N] [BorelSpace N] [LindelofSpace N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]

/-- The image of a measurable set under an equal-dimensional `C¹` immersion has the
volume of that set for the pullback metric, provided the map is injective on the set. -/
theorem riemannianVolume_image_eq_pullback {f : M → N} {s : Set M}
    (hf : ContMDiff I J 1 f) (hi : ∀ x, Function.Injective (mfderiv I J f x))
    (hs : MeasurableSet s) (hinj : InjOn f s)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) :
    letI : IsContMDiffRiemannianBundle J 0 F (fun y : N ↦ TangentSpace J y) :=
      IsContinuousRiemannianBundle.toIsContMDiffZero
    let g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := J) (n := 0) (F := F) (V := fun y : N ↦ TangentSpace J y)
    riemannianVolume J N (f '' s) =
      riemannianVolume I (WithMetric (g.pullback f (by simpa using hf) hi))
        (WithMetric.ofWithMetric ⁻¹' s) := by
  let : IsContMDiffRiemannianBundle J 0 F (fun y : N ↦ TangentSpace J y) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  let g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := J) (n := 0) (F := F) (V := fun y : N ↦ TangentSpace J y)
  let gp := g.pullback f (by simpa using hf) hi
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gp.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    instIsContinuousRiemannianBundle gp.toContinuousRiemannianMetric
  have hinner (x : M) (_hx : x ∈ s) (v w : TangentSpace I x) :
      ⟪mfderiv I J f x v, mfderiv I J f x w⟫_ℝ = ⟪v, w⟫_ℝ := by
    rw [gp.inner_riemannianBundle]
    exact (ContMDiffRiemannianMetric.pullback_ofIsContMDiffRiemannianBundle_inner
      f (by simpa using hf) hi x v w).symm
  exact (riemannianVolume_image_of_inner_mfderiv hs hinj hinner hdim).trans
    ((WithMetric.measurePreserving_ofWithMetric gp).measure_preimage hs.nullMeasurableSet).symm

end TauCeti

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n n' : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- On the common underlying manifold, changing the bundle metric multiplies Riemannian volume
by the relative density of the new metric with respect to the old one. -/
theorem riemannianVolume_eq_withDensity_relativeVolumeDensity
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (g' : ContMDiffRiemannianMetric I n' E (fun x : M ↦ TangentSpace I x)) :
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
     letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
       instIsContinuousRiemannianBundle g'.toContinuousRiemannianMetric
     riemannianVolume I M) =
      (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
       letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
         instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
       (riemannianVolume I M).withDensity
         fun x ↦ ENNReal.ofReal (relativeVolumeDensity g g' x)) := by
  have h_old := WithMetric.measurePreserving_ofWithMetric g
  have h_new := WithMetric.measurePreserving_ofWithMetric g'
  have h_change := g.riemannianVolume_eq_map_withDensity_relativeVolumeDensity g'
  have h_copy := (WithMetric.measurableEmbedding_toWithMetric_ofWithMetric g g').measurable
  let w : M → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (relativeVolumeDensity g g' x)
  have hw : Measurable w := (continuous_relativeVolumeDensity g g').measurable.ennreal_ofReal
  rw [← h_new.map_eq, ← h_old.map_eq, h_change, Measure.map_map h_new.measurable h_copy]
  exact Measure.map_withDensity_comp h_old.measurable.aemeasurable hw.aemeasurable

end Bundle.ContMDiffRiemannianMetric
