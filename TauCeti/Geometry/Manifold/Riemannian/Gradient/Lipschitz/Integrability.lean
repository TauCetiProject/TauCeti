/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Lipschitz.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame

/-!
# Square-integrable gradients of compactly supported Lipschitz functions

The squared norm of a Lipschitz function's Riemannian gradient is measurable in local
coordinates. For a compactly supported Lipschitz function, the pointwise gradient bound
then gives square integrability.
-/

public section

open Bundle MeasureTheory Riemannian.Tensor Set
open scoped ContDiff Manifold NNReal

namespace LipschitzWith

open TauCeti TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section Measurability

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE in
private theorem aestronglyMeasurable_norm_sq_mgradient_chart
    (f : M → ℝ) (a : M) (μ : Measure M) :
    AEStronglyMeasurable (fun x ↦ ‖mgradient I f x‖ ^ 2)
      (μ.restrict (chartAt H a).source) := by
  let e := extChartAt I a
  let d (x : M) (j : Fin (Module.finrank ℝ E)) :=
    fderiv ℝ (f ∘ e.symm) (e x) (Module.finBasis ℝ E j)
  have hs := (chartAt H a).open_source.measurableSet
  have he : ContinuousOn e (chartAt H a).source := by
    rw [← extChartAt_source (I := I)]
    exact continuousOn_extChartAt a
  have hd (j : Fin (Module.finrank ℝ E)) :
      AEStronglyMeasurable (fun x ↦ d x j) (μ.restrict (chartAt H a).source) :=
    ((measurable_fderiv_apply_const ℝ (f ∘ e.symm) (Module.finBasis ℝ E j)).comp_aemeasurable
      (he.aemeasurable hs)).aestronglyMeasurable
  have hform (x : M) (hx : x ∈ (chartAt H a).source) :
      ‖mgradient I f x‖ ^ 2 = ∑ i, d x i * (∑ j, chartInvGramMatrix (I := I) a x i j * d x j) := by
    have hrange : range I ∈ nhds (extChartAt I a x) := by
      apply Filter.mem_of_superset (mem_interior_iff_mem_nhds.1
        ((I.isInteriorPoint_iff_of_mem_atlas one_ne_zero (chart_mem_atlas H a) hx).1
          BoundarylessManifold.isInteriorPoint))
      exact extChartAt_target_subset_range a
    have hcoord (j : Fin (Module.finrank ℝ E)) :
        mvfderiv I f x (chartLocalFrame (I := I) a j x) = d x j := by
      simpa only [chartLocalFrame_def, fderivWithin_of_mem_nhds hrange] using
        (Module.finBasis ℝ E).mvfderiv_localFrame_trivializationAt_eq_fderivWithin (I := I) a hx f j
    rw [norm_mgradient_eq_norm_mvfderiv,
      norm_sq_eq_dotProduct_chartInvGramMatrix_mulVec a hx]
    simp only [dotProduct, Matrix.mulVec, hcoord]
  refine AEStronglyMeasurable.congr (f := fun x ↦
      ∑ i, d x i * (∑ j, chartInvGramMatrix (I := I) a x i j * d x j)) ?_
    ((ae_restrict_iff' hs).2 (Filter.Eventually.of_forall fun x hx ↦ (hform x hx).symm))
  have : IsManifold I (0 + 1) M := by rwa [zero_add]
  have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hd i).mul ?_
  refine Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_
  have hG := contMDiffOn_chartInvGramMatrix_entry (I := I) (n := 0) a i j
  rw [TangentBundle.trivializationAt_baseSet] at hG
  exact (hG.continuousOn.aestronglyMeasurable hs).mul (hd j)

end Measurability

variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The squared norm of the Riemannian gradient of a compactly supported Lipschitz function on a
boundaryless manifold is integrable with respect to Riemannian volume. -/
theorem integrable_norm_sq_mgradient
    [LindelofSpace M] [IsRiemannianManifold I M] {f : M → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hc : HasCompactSupport f) :
    Integrable (fun x ↦ ‖mgradient I f x‖ ^ 2) (riemannianVolume I M) := by
  classical
  have hzero (x : M) (hx : x ∉ tsupport f) : ‖mgradient I f x‖ ^ 2 = 0 := by
    simp [mgradient_eq_zero_of_notMem_tsupport hx]
  obtain ⟨t, ht⟩ := hc.isCompact.elim_finite_subcover (fun a : M ↦ (chartAt H a).source)
    (fun a ↦ (chartAt H a).open_source) fun x _ ↦ mem_iUnion.2 ⟨x, mem_chart_source H x⟩
  have hcover : (⋃ a : t, (chartAt H (a : M)).source) ∪ (tsupport f)ᶜ = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    by_cases hx : x ∈ tsupport f
    · obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (ht hx)
      exact Or.inl (mem_iUnion.2 ⟨⟨a, ha⟩, hxa⟩)
    · exact Or.inr hx
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖mgradient I f x‖ ^ 2) (riemannianVolume I M) := by
    rw [← Measure.restrict_univ (μ := riemannianVolume I M), ← hcover,
      aestronglyMeasurable_union_iff, aestronglyMeasurable_iUnion_iff]
    refine ⟨fun a ↦ aestronglyMeasurable_norm_sq_mgradient_chart f a _, ?_⟩
    exact aestronglyMeasurable_const.congr ((ae_restrict_iff'
      (isClosed_tsupport f).isOpen_compl.measurableSet).2
        (Filter.Eventually.of_forall fun x hx ↦ (hzero x hx).symm))
  refine Integrable.mono' ((integrableOn_const hc.isCompact.measure_lt_top.ne
    (C := (K : ℝ) ^ 2)).integrable_indicator (isClosed_tsupport f).measurableSet) hmeas
    (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ tsupport f
  · rw [indicator_of_mem hx, Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hf.norm_mgradient_le x) 2
  · rw [indicator_of_notMem hx, hzero x hx, norm_zero]

end LipschitzWith
