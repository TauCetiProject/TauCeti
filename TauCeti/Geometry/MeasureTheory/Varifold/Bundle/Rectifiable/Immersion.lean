/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ImmersionHausdorff
public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.ImmersedSheet
public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.Rectifiable.IsRectifiable
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Immersed manifolds are integral varifolds

Let `f : M → N` be a `C¹` immersion of a second countable manifold `M` of dimension `k` into a
Riemannian manifold `N`, and let `m : ℕ`. The varifold `TauCeti.grassmannBundle.immersionMeasure`
of the immersion, with multiplicity `m` and a measure `μ` on `M`, is of the form `v(f(M), θ)` as
soon as its weight `m f_* μ` is `θ μHE[k]⌞f(M)`
(`TauCeti.grassmannBundle.immersionMeasure_eq_rectifiableVarifold`).

If `f` is an isometric immersion of a Riemannian manifold and `μ` is its Riemannian volume, then
this holds with `θ(y) = m · #f⁻¹(y)`
(`TauCeti.grassmannBundle.immersionMeasure_riemannianVolume_eq_rectifiableVarifold`), and with
`θ = m` when `f` is injective
(`TauCeti.grassmannBundle.immersionMeasure_riemannianVolume_eq_rectifiableVarifold_of_injective`).
So the varifold of an isometric immersion is rectifiable, and it is integral when it is finite on
compact sets, for instance when `f` is proper
(`TauCeti.grassmannBundle.isIntegerRectifiable_immersionMeasure_riemannianVolume`).

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §15 and §38.
-/

public section

open Bundle Filter Function MeasureTheory Measure Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace Manifold

namespace TauCeti.grassmannBundle

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G} [I.Boundaryless] [J.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [EMetricSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] [IsRiemannianManifold J N]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] {f : M → N}
  (hi : ∀ x, Injective (mfderiv I J f x)) (hf : ContMDiff I J 1 f)

include hf in
/-- The range of a `C¹` immersion of a manifold of dimension `k` is countably `k`-rectifiable and
measurable. -/
private theorem range_facts (hi : ∀ x, Injective (mfderiv I J f x)) :
    CountablyRectifiable (finrank ℝ E) (range f) ∧ MeasurableSet (range f) := by
  have : IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := 1)
  have hd (x : M) (_ : x ∈ univ) := hf.mdifferentiableAt one_ne_zero (x := x)
  rw [← image_univ]
  exact ⟨Manifold.countablyRectifiable_image_of_mdifferentiableAt rfl .univ hd,
    Manifold.measurableSet_image_of_injective_mfderiv .univ hd fun x _ ↦ hi x⟩

include hf in
/-- **The varifold of an immersion is rectifiable.** Let `f : M → N` be a `C¹` immersion of a
manifold of dimension `k`. If the weight `m f_* μ` of the varifold of `f`, with multiplicity `m` and
the measure `μ` on `M`, is `θ μHE[k]` on the range of `f`, then this varifold is `v(f(M), θ)`. -/
theorem immersionMeasure_eq_rectifiableVarifold {μ : Measure M} {m : ℕ} {θ : N → ℝ≥0∞}
    (hμ : (m : ℝ≥0∞) • μ.map f = (μHE[finrank ℝ E].restrict (range f)).withDensity θ) :
    immersionMeasure I J hi μ m = rectifiableVarifold J (finrank ℝ E) (range f) θ := by
  have : IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := 1)
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hlift := continuous_immersionLift I J hi hf
  have hw := (weight_immersionMeasure I J hi μ m hlift.aemeasurable).trans hμ
  obtain ⟨hS, hSm⟩ := range_facts hf hi
  obtain ⟨T, hT⟩ := Manifold.exists_isTangentPlaneField J hS hSm.nullMeasurableSet
  refine (eq_rectifiableVarifold_iff hS hSm.nullMeasurableSet hT).2 ⟨hw, ?_⟩
  -- The tangent planes of `f` are those of `T` at almost every point.
  have htan := hT.ae_eq_range_mfderiv (J := I) (f := f) .univ
    (fun x _ ↦ hf.mdifferentiableAt one_ne_zero) (fun x _ ↦ hi x) (image_subset_range f univ)
  have hac : weight (immersionMeasure I J hi μ m) ≪ μHE[finrank ℝ E] :=
    hw ▸ (withDensity_absolutelyContinuous _ _).trans
      Measure.restrict_le_self.absolutelyContinuous
  have hrange : ∀ᵐ p ∂immersionMeasure I J hi μ m,
      p ∈ range fun x ↦ immersionLift I J (hi x) := by
    rw [immersionMeasure_def]
    exact ae_smul_measure
      ((ae_map_iff hlift.aemeasurable (isSigmaCompact_range hlift).measurableSet).2
        (.of_forall fun x ↦ mem_range_self x)) _
  filter_upwards [hrange, ae_of_ae_map measurable_proj.aemeasurable
    (weight_def (immersionMeasure I J hi μ m) ▸ hac.ae_le htan)] with p ⟨x, hx⟩ hp
  subst hx
  have h := hp x (mem_univ x) (proj_immersionLift I J (hi x)).symm
  refine (range_snd_immersionLift I J (hi x)).trans (h.symm.trans ?_)
  -- The base point of the lift is `f x`; the tangent spaces of `N` are the model space.
  exact congrArg (β := Submodule ℝ F) (fun y : N ↦ T y)
    ((proj_immersionLift I J (hi x)).symm.trans (proj_apply _))

section Volume

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  (hinner : ∀ x (v w : TangentSpace I x), ⟪mfderiv I J f x v, mfderiv I J f x w⟫_ℝ = ⟪v, w⟫_ℝ)
  (m : ℕ)
include hf hinner

/-- **The varifold of an isometric immersion.** Let `f : M → N` be an isometric immersion of a
Riemannian manifold of dimension `k`. The varifold of `f` with multiplicity `m`, for the Riemannian
volume of `M`, is `v(f(M), θ)`, where `θ(y)` is `m` times the number of points of `f⁻¹(y)`. -/
theorem immersionMeasure_riemannianVolume_eq_rectifiableVarifold :
    immersionMeasure I J hi (riemannianVolume I M) m = rectifiableVarifold J (finrank ℝ E) (range f)
      fun y ↦ m * ((f ⁻¹' {y}).encard : ℝ≥0∞) := by
  have : IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := 1)
  refine immersionMeasure_eq_rectifiableVarifold hi hf ?_
  rw [map_riemannianVolume_eq_withDensity_encard hf hinner,
    ← withDensity_indicator (range_facts hf hi).2,
    ← withDensity_smul' _ _ (ENNReal.natCast_ne_top m)]
  congr 1
  ext y
  by_cases hy : y ∈ range f
  · rw [indicator_of_mem hy, Pi.smul_apply, smul_eq_mul]
  · rw [indicator_of_notMem hy, Pi.smul_apply, preimage_singleton_eq_empty.2 hy]
    simp

/-- **The varifold of an injective isometric immersion** `f`, for the Riemannian volume and with
multiplicity `m`, is `v(f(M), m)`. -/
theorem immersionMeasure_riemannianVolume_eq_rectifiableVarifold_of_injective (hinj : Injective f) :
    immersionMeasure I J hi (riemannianVolume I M) m =
      rectifiableVarifold J (finrank ℝ E) (range f) fun _ ↦ m := by
  have : IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := 1)
  refine immersionMeasure_eq_rectifiableVarifold hi hf ?_
  rw [map_riemannianVolume_eq_restrict_euclideanHausdorffMeasure_of_contMDiff hf hinj hinner,
    withDensity_const]

/-- The varifold of an isometric immersion, for the Riemannian volume, is rectifiable. -/
theorem isRectifiable_immersionMeasure_riemannianVolume :
    IsRectifiable (immersionMeasure I J hi (riemannianVolume I M) m) := by
  have : IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := 1)
  rw [immersionMeasure_riemannianVolume_eq_rectifiableVarifold hi hf hinner m]
  obtain ⟨hS, hSm⟩ := range_facts hf hi
  exact isRectifiable_rectifiableVarifold hS hSm.nullMeasurableSet
    ((aemeasurable_encard_fiber_of_inner_mfderiv hf hinner).const_mul _).restrict

/-- **Immersed manifolds are integral varifolds.** The varifold of an isometric immersion `f`, for
the Riemannian volume, is integral when it is finite on compact sets. By
`TauCeti.grassmannBundle.isFiniteMeasureOnCompacts_immersionMeasure` it is when `f` is proper. -/
theorem isIntegerRectifiable_immersionMeasure_riemannianVolume
    [IsFiniteMeasureOnCompacts (immersionMeasure I J hi (riemannianVolume I M) m)] :
    IsIntegerRectifiable (immersionMeasure I J hi (riemannianVolume I M) m) := by
  have : IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := 1)
  have h := immersionMeasure_riemannianVolume_eq_rectifiableVarifold hi hf hinner m
  obtain ⟨hS, hSm⟩ := range_facts hf hi
  have hθ : AEMeasurable (fun y ↦ (m * ((f ⁻¹' {y}).encard : ℝ≥0∞)))
      (μHE[finrank ℝ E].restrict (range f)) :=
    ((aemeasurable_encard_fiber_of_inner_mfderiv hf hinner).const_mul _).restrict
  have hfin : IsFiniteMeasureOnCompacts (rectifiableVarifold J (finrank ℝ E) (range f)
      fun y ↦ m * ((f ⁻¹' {y}).encard : ℝ≥0∞)) := h ▸ ‹_›
  rw [h, isIntegerRectifiable_rectifiableVarifold_iff hS hSm.nullMeasurableSet hθ]
  filter_upwards [ae_lt_top_of_isFiniteMeasureOnCompacts (I := J) hS hSm.nullMeasurableSet
    hθ] with y hy hyS
  rcases eq_or_ne m 0 with rfl | hm
  · exact ⟨0, by simp⟩
  have hc : (f ⁻¹' {y}).encard ≠ ⊤ := fun h ↦ by
    have := hy hyS
    simp [h, ENNReal.mul_top, hm] at this
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hc
  exact ⟨m * n, by rw [← hn]; simp⟩

end Volume

end TauCeti.grassmannBundle
