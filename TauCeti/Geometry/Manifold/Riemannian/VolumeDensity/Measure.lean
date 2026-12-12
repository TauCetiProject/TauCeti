/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ExtChartAt
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfCoordinates
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Geometry.Manifold.Measure.Chart.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Riemannian volume in a chart

A continuous Riemannian metric determines a measure locally by weighting coordinate Lebesgue
measure with the positive square root of the metric Gram determinant. This file constructs that
measure on the source of each preferred manifold chart and proves that the resulting measures
agree on chart overlaps. The compatibility theorem is the descent input for assembling the
Riemannian volume measure on the whole manifold.

The coordinate Lebesgue measure is `Module.finBasis ℝ E |>.addHaar`, matching the basis used by
`TauCeti.chartVolumeDensity`. The overlap proof applies Mathlib's change-of-variables theorem to
the extended chart transition and uses
`TauCeti.chartVolumeDensity_symm_apply_changeChart_fderivWithin` for its Jacobian factor.

The construction works without an orientation and for manifolds with boundary or corners. It
follows J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
Proposition 2.44.

## Main definitions

* `TauCeti.chartRiemannianVolume`: the Riemannian volume measure supplied by one preferred chart.

## Main results

* `TauCeti.continuousOn_chartVolumeDensity_extChartAt_symm`: the chart density of a continuous
  metric, read in coordinates, is continuous on the chart target.
* `TauCeti.exists_ball_subset_target_chartVolumeDensity_mem_Icc`: on a small coordinate ball about
  the chart image of a point `α`, whose chart preimage lies in a given neighbourhood of `α`, the
  chart density is within a factor `1 ± δ` of its value at `α`.
* `TauCeti.aemeasurable_ofReal_chartVolumeDensity_extChartAt_symm`: it is a.e.-measurable on
  every measurable subset of the chart target.
* `TauCeti.chartRiemannianVolume_apply`: the coordinate integral formula.
* `TauCeti.setLIntegral_chartRiemannianVolume`, `TauCeti.setIntegral_chartRiemannianVolume`:
  integration against a chart volume in coordinates.
* `TauCeti.chartRiemannianVolume_restrict_source`: a chart volume is supported on its source.
* `TauCeti.chartRiemannianVolume_restrict_overlap`: chart volume measures agree on overlaps.
* `TauCeti.map_addHaar_eq_chartVolumeDensity_inv_smul_volume`: in coordinates which are
  orthonormal for the metric at the chart centre, the coordinate measure is the volume of
  Euclidean space divided by the chart density at the centre.
* `TauCeti.exists_equiv_map_addHaar_eq_smul_volume`: such coordinates exist at every point.
-/

public section

open Bundle FiberBundle MeasureTheory Riemannian.Tensor Set
open scoped ENNReal Manifold

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- The coordinate density in a chart, extended measurably by zero off the chart target. -/
private structure ChartVolumeDensityData (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (alpha : M) where
  toFun : E → ℝ≥0∞
  measurable_toFun : Measurable toFun
  eq_on_target : Set.EqOn toFun
    (fun y ↦ ENNReal.ofReal (chartVolumeDensity (I := I) alpha ((extChartAt I alpha).symm y)))
    (extChartAt I alpha).target

omit [MeasurableSpace M] [BorelSpace M] in
/-- The chart density of a continuous metric, read in coordinates, is continuous on the chart
target. -/
theorem continuousOn_chartVolumeDensity_extChartAt_symm
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (α : M) :
    ContinuousOn (fun y ↦ chartVolumeDensity (I := I) α ((extChartAt I α).symm y))
      (extChartAt I α).target := by
  have : IsManifold I (0 + 1) M := by
    simpa using (inferInstance : IsManifold I 1 M)
  have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  apply (contMDiffOn_chartVolumeDensity (I := I) (n := 0) α).continuousOn.comp
    (continuousOn_extChartAt_symm α)
  intro y hy
  simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source,
    PartialEquiv.symm_target] using (extChartAt I α).symm.map_source hy

omit [MeasurableSpace M] [BorelSpace M] in
open scoped Topology in
/-- Around the chart image of `α` there is a coordinate ball in the chart target whose chart
preimage lies in a given neighbourhood `U` of `α`, and on which the chart density of a continuous
metric is within a factor `1 ± δ` of its value at `α`. -/
theorem exists_ball_subset_target_chartVolumeDensity_mem_Icc
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [I.Boundaryless] (α : M)
    {δ : ℝ} (hδ : 0 < δ) {U : Set M} (hU : U ∈ 𝓝 α) :
    ∃ R > 0, Metric.ball (extChartAt I α α) R ⊆ (extChartAt I α).target ∧
      ∀ y ∈ Metric.ball (extChartAt I α α) R, (extChartAt I α).symm y ∈ U ∧
        chartVolumeDensity (I := I) α ((extChartAt I α).symm y) ∈
          Icc ((1 - δ) * chartVolumeDensity (I := I) α α)
            ((1 + δ) * chartVolumeDensity (I := I) α α) := by
  set φ := extChartAt I α
  set ρ := chartVolumeDensity (I := I) α
  have hρα : 0 < ρ α := chartVolumeDensity_pos α (FiberBundle.mem_baseSet_trivializationAt' α)
  have hρc : ContinuousAt (fun y ↦ ρ (φ.symm y)) (φ α) :=
    (continuousOn_chartVolumeDensity_extChartAt_symm (I := I) α).continuousAt
      (extChartAt_target_mem_nhds α)
  have hρφ : ρ (φ.symm (φ α)) = ρ α := by rw [extChartAt_to_inv]
  have hρev : ∀ᶠ y in 𝓝 (φ α), ρ (φ.symm y) ∈ Icc ((1 - δ) * ρ α) ((1 + δ) * ρ α) :=
    hρc.eventually (Icc_mem_nhds (by beta_reduce; rw [hρφ]; nlinarith)
      (by beta_reduce; rw [hρφ]; nlinarith))
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
    (Filter.inter_mem (extChartAt_target_mem_nhds (I := I) α) (extChartAt_preimage_mem_nhds hU))
    hρev)
  exact ⟨R, hR, fun y hy ↦ (hball hy).1.1, fun y hy ↦ ⟨(hball hy).1.2, (hball hy).2⟩⟩

omit [MeasurableSpace M] [BorelSpace M] in
/-- The chart density of a continuous metric, read in coordinates, is a.e.-measurable for every
measure restricted to a measurable subset of the chart target. -/
theorem aemeasurable_ofReal_chartVolumeDensity_extChartAt_symm
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (α : M) {A : Set E}
    (hA : MeasurableSet A) (hAt : A ⊆ (extChartAt I α).target) (μ : Measure E) :
    AEMeasurable (fun y ↦ ENNReal.ofReal (chartVolumeDensity (I := I) α ((extChartAt I α).symm y)))
      (μ.restrict A) :=
  (ENNReal.continuous_ofReal.comp_continuousOn
    ((continuousOn_chartVolumeDensity_extChartAt_symm α).mono hAt)).aemeasurable hA

private def chartVolumeDensityData
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (alpha : M) :
    ChartVolumeDensityData I M alpha := by
  let target := (extChartAt I alpha).target
  let density := fun y ↦
    ENNReal.ofReal (chartVolumeDensity (I := I) alpha ((extChartAt I alpha).symm y))
  have htarget : MeasurableSet target := by
    simpa only [target, Set.range_domRestrict, PartialEquiv.image_source_eq_target] using
      (measurableEmbedding_extChartAt_restrict (I := I) alpha).measurableSet_range
  have hdensity : ContinuousOn density target :=
    ENNReal.continuous_ofReal.comp_continuousOn
      (continuousOn_chartVolumeDensity_extChartAt_symm alpha)
  classical
  refine
    { toFun := target.piecewise density 0
      measurable_toFun := hdensity.measurable_piecewise continuousOn_const htarget
      eq_on_target := by
        intro y hy
        exact Set.piecewise_eq_of_mem _ _ _ hy }

/-- The local Riemannian volume measure supplied by the preferred chart at `α`. It is supported
on the source of that chart. -/
def chartRiemannianVolume
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (α : M) : Measure M :=
  (((Module.finBasis ℝ E).addHaar.withDensity (chartVolumeDensityData (I := I) α).toFun).comap
        ((extChartAt I α).source.domRestrict (extChartAt I α))).map Subtype.val

/-- Integrability against chart volume is integrability of the density-weighted
coordinate expression on the chart target. -/
theorem integrable_chartRiemannianVolume_iff
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (α : M) (φ : M → F) :
    Integrable φ (chartRiemannianVolume (I := I) α) ↔
      IntegrableOn
        (fun y ↦ chartVolumeDensity (I := I) α ((extChartAt I α).symm y) •
          φ ((extChartAt I α).symm y)) (extChartAt I α).target (Module.finBasis ℝ E).addHaar := by
  set e := extChartAt I α
  set d := chartVolumeDensityData (I := I) α
  have hR : MeasurableEmbedding (e.source.domRestrict e) :=
    measurableEmbedding_extChartAt_restrict α
  have hval : MeasurableEmbedding (Subtype.val : e.source → M) :=
    MeasurableEmbedding.subtypeVal (isOpen_extChartAt_source α).measurableSet
  have hφ : (fun y ↦ φ (e.symm y)) ∘ e.source.domRestrict e =
      φ ∘ (Subtype.val : e.source → M) :=
    funext fun z ↦ congrArg φ (e.left_inv z.property)
  -- Carry the source measure to the range of the restricted chart.
  rw [chartRiemannianVolume, hval.integrable_map_iff, ← hφ, ← hR.integrable_map_iff,
    hR.map_comap, Set.range_domRestrict, e.image_source_eq_target, restrict_withDensity' _ _]
  have hd : ∀ᵐ y ∂(Module.finBasis ℝ E).addHaar.restrict e.target,
      d.toFun y = ENNReal.ofReal (chartVolumeDensity (I := I) α (e.symm y)) :=
    (ae_restrict_iff' (measurableSet_extChartAt_target α)).2 (.of_forall d.eq_on_target)
  rw [integrable_withDensity_iff_integrable_smul₀' d.measurable_toFun.aemeasurable
    (hd.mono fun y hy ↦ hy ▸ ENNReal.ofReal_lt_top)]
  exact integrable_congr (hd.mono fun y hy ↦ by
    simp only [hy, ENNReal.toReal_ofReal (chartVolumeDensity_nonneg _ _)])

/-- **Integration in coordinates** against a chart volume measure: the integral of `φ` over a
measurable set `s` is the coordinate integral, over the image of the part of `s` in the chart
source, of `φ` read in the chart times the chart density. No measurability of `φ` is needed. -/
theorem setLIntegral_chartRiemannianVolume
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (α : M) {s : Set M} (hs : MeasurableSet s) (φ : M → ℝ≥0∞) :
    ∫⁻ x in s, φ x ∂chartRiemannianVolume (I := I) α =
      ∫⁻ y in (extChartAt I α) '' (s ∩ (extChartAt I α).source),
        ENNReal.ofReal (chartVolumeDensity (I := I) α ((extChartAt I α).symm y)) *
          φ ((extChartAt I α).symm y) ∂(Module.finBasis ℝ E).addHaar := by
  set e := extChartAt I α
  set d := chartVolumeDensityData (I := I) α
  have hR : MeasurableEmbedding (e.source.domRestrict e) :=
    measurableEmbedding_extChartAt_restrict α
  have hval : MeasurableEmbedding (Subtype.val : e.source → M) :=
    MeasurableEmbedding.subtypeVal (isOpen_extChartAt_source α).measurableSet
  have himage : e.source.domRestrict e '' (Subtype.val ⁻¹' s) = e '' (s ∩ e.source) :=
    Set.image_domRestrict _ _ _
  have hA : MeasurableSet (e '' (s ∩ e.source)) := by
    rw [← himage]
    exact hR.measurableSet_image.mpr (hs.preimage measurable_subtypeVal)
  have htarget : e '' (s ∩ e.source) ⊆ e.target :=
    e.image_source_eq_target.subset.trans' (Set.image_mono inter_subset_right)
  -- Read `φ` on the chart source through the coordinate map `e`.
  have hφ (μ : Measure e.source) : ∫⁻ z, φ z ∂μ =
      ∫⁻ z, (fun y ↦ φ (e.symm y)) (e.source.domRestrict e z) ∂μ :=
    lintegral_congr fun z ↦ by simp only [Set.domRestrict_apply, e.left_inv z.property]
  rw [chartRiemannianVolume, hval.restrict_map, hval.lintegral_map, hR.restrict_comap, himage, hφ]
  refine (hR.lintegral_map (fun y ↦ φ (e.symm y))).symm.trans ?_
  rw [hR.map_comap, Measure.restrict_restrict hR.measurableSet_range,
    Set.inter_eq_right.2 (himage ▸ Set.image_subset_range _ _),
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _ d.measurable_toFun _ hA
      ((ae_restrict_iff' hA).2 (Filter.Eventually.of_forall fun y hy ↦ ?_))]
  · refine setLIntegral_congr_fun hA fun y hy ↦ ?_
    rw [Pi.mul_apply, d.eq_on_target (htarget hy)]
  · rw [d.eq_on_target (htarget hy)]
    exact ENNReal.ofReal_lt_top

/-- **Integration in coordinates** against a chart volume measure, for Bochner integrals: the
integral of `φ` over a measurable set `s` is the coordinate integral, over the image of the part of
`s` in the chart source, of `φ` read in the chart weighted by the chart density. No measurability
or integrability of `φ` is needed. -/
theorem setIntegral_chartRiemannianVolume
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : M) {s : Set M} (hs : MeasurableSet s) (φ : M → F) :
    ∫ x in s, φ x ∂chartRiemannianVolume (I := I) α =
      ∫ y in (extChartAt I α) '' (s ∩ (extChartAt I α).source),
        chartVolumeDensity (I := I) α ((extChartAt I α).symm y) • φ ((extChartAt I α).symm y)
          ∂(Module.finBasis ℝ E).addHaar := by
  set e := extChartAt I α
  set d := chartVolumeDensityData (I := I) α
  have hA : MeasurableSet (e '' (s ∩ e.source)) :=
    (hs.inter (isOpen_extChartAt_source α).measurableSet).image_extChartAt α inter_subset_right
  have htarget : e '' (s ∩ e.source) ⊆ e.target :=
    e.image_source_eq_target.subset.trans' (Set.image_mono inter_subset_right)
  rw [chartRiemannianVolume, setIntegral_map_comap_withDensity_extChartAt α _ hs
    d.measurable_toFun.aemeasurable
    ((ae_restrict_iff' hA).2 (Filter.Eventually.of_forall fun y hy ↦ ?_))]
  · refine setIntegral_congr_fun hA fun y hy ↦ ?_
    rw [d.eq_on_target (htarget hy), ENNReal.toReal_ofReal (chartVolumeDensity_nonneg _ _)]
  · rw [d.eq_on_target (htarget hy)]
    exact ENNReal.ofReal_lt_top

/-- A chart volume measure evaluates a measurable set by integrating the chart density over its
coordinate image inside the chart source. -/
theorem chartRiemannianVolume_apply
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (α : M) {s : Set M} (hs : MeasurableSet s) :
    chartRiemannianVolume (I := I) α s =
      ∫⁻ y in (extChartAt I α) '' (s ∩ (extChartAt I α).source),
        ENNReal.ofReal (chartVolumeDensity (I := I) α ((extChartAt I α).symm y))
          ∂(Module.finBasis ℝ E).addHaar := by
  simpa only [mul_one, setLIntegral_one] using
    setLIntegral_chartRiemannianVolume (I := I) α hs (fun _ ↦ 1)

/-- A nonempty open subset of a chart source has positive chart volume. -/
theorem chartRiemannianVolume_pos_of_isOpen_subset_source
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (α : M)
    {s : Set M} (hs : IsOpen s) (hsub : s ⊆ (chartAt H α).source) (hne : s.Nonempty) :
    0 < chartRiemannianVolume (I := I) α s := by
  let e := extChartAt I α
  let d := chartVolumeDensityData (I := I) α
  have hsub' : s ⊆ e.source := by
    simpa only [e, extChartAt_source] using hsub
  have hmeasure : 0 < (Module.finBasis ℝ E).addHaar (e '' s) := by
    have h := measure_image_extChartAt_inter_source_pos (I := I) hs (x := α)
      (hne.mono fun z hz ↦ ⟨hz, hsub' hz⟩) (Module.finBasis ℝ E).addHaar
    rwa [inter_eq_left.2 hsub'] at h
  rw [chartRiemannianVolume_apply α hs.measurableSet]
  have himage : e '' (s ∩ e.source) = e '' s := by
    rw [inter_eq_left.mpr hsub']
  rw [himage]
  have himage_measurable : MeasurableSet (e '' s) := by
    rw [← himage]
    simpa only [e, inter_comm] using hs.measurableSet_image_extChartAt_source_inter α
  have heq :
      (∫⁻ y in e '' s,
          ENNReal.ofReal (chartVolumeDensity (I := I) α (e.symm y))
            ∂(Module.finBasis ℝ E).addHaar) =
        ∫⁻ y in e '' s, d.toFun y ∂(Module.finBasis ℝ E).addHaar := by
    apply setLIntegral_congr_fun himage_measurable
    rintro y ⟨z, hz, rfl⟩
    exact (d.eq_on_target (e.map_source (hsub' hz))).symm
  rw [heq, setLIntegral_pos_iff d.measurable_toFun]
  have hsupport : e '' s ⊆ Function.support d.toFun := by
    rintro y ⟨z, hz, rfl⟩
    apply Function.mem_support.mpr
    rw [d.eq_on_target (e.map_source (hsub' hz))]
    have hinv : (extChartAt I α).symm (e z) = z := e.left_inv (hsub' hz)
    exact (ENNReal.ofReal_pos.mpr (chartVolumeDensity_pos α (by
      rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I α]
      rw [hinv]
      exact hsub' hz))).ne'
  rw [inter_eq_right.mpr hsupport]
  exact hmeasure

/-- A chart volume gives positive mass to the source of a chart. -/
theorem chartRiemannianVolume_pos
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (α : M) :
    0 < chartRiemannianVolume (I := I) α (chartAt H α).source := by
  exact chartRiemannianVolume_pos_of_isOpen_subset_source α (chartAt H α).open_source
    subset_rfl ⟨α, mem_chart_source H α⟩

/-- A chart volume measure is supported on the source of its chart. -/
@[simp]
theorem chartRiemannianVolume_restrict_source
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (α : M) :
    (chartRiemannianVolume (I := I) α).restrict (chartAt H α).source =
      chartRiemannianVolume (I := I) α := by
  ext s hs
  rw [Measure.restrict_apply hs, chartRiemannianVolume_apply α
    (hs.inter (chartAt H α).open_source.measurableSet), chartRiemannianVolume_apply α hs]
  congr 2
  simp only [extChartAt_source, inter_assoc, inter_self]

omit [MeasurableSpace M] [BorelSpace M] in
/-- On the overlap of two chart sources, the `α` coordinate density is the `β` coordinate density
times the absolute Jacobian determinant of the change of chart, read at the `α` coordinates. -/
private theorem ofReal_chartVolumeDensity_eq_mul_abs_det (α β : M) {x : M}
    (hxα : x ∈ (extChartAt I α).source) (hxβ : x ∈ (extChartAt I β).source) :
    ENNReal.ofReal (chartVolumeDensity (I := I) α x) =
      ENNReal.ofReal
          |(fderivWithin ℝ ((extChartAt I β) ∘ (extChartAt I α).symm) (Set.range I)
              ((extChartAt I α) x)).det| *
        ENNReal.ofReal (chartVolumeDensity (I := I) β x) := by
  have hy : extChartAt I α x ∈ ((extChartAt I α).symm ≫ extChartAt I β).source := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source, mem_inter_iff, mem_preimage,
      (extChartAt I α).left_inv hxα]
    exact ⟨(extChartAt I α).map_source hxα, hxβ⟩
  have h := chartVolumeDensity_symm_apply_changeChart_fderivWithin (I := I) α β hy
  rw [(extChartAt I α).left_inv hxα] at h
  rw [h, ENNReal.ofReal_mul (abs_nonneg _)]

/-- Coordinate form of the cocycle condition: on a measurable subset `t` of the overlap of two
chart sources, the `α` and `β` coordinate integrals of the chart densities over the images of `t`
agree. -/
private theorem setLIntegral_chartVolumeDensity_image_eq (α β : M) {t : Set M}
    (ht : MeasurableSet t)
    (htα : t ⊆ (extChartAt I α).source) (htβ : t ⊆ (extChartAt I β).source) :
    ∫⁻ y in (extChartAt I α) '' t,
        ENNReal.ofReal (chartVolumeDensity (I := I) α ((extChartAt I α).symm y))
          ∂(Module.finBasis ℝ E).addHaar =
      ∫⁻ y in (extChartAt I β) '' t,
        ENNReal.ofReal (chartVolumeDensity (I := I) β ((extChartAt I β).symm y))
          ∂(Module.finBasis ℝ E).addHaar := by
  -- Work on the α-coordinate image of the measurable part of the overlap.
  let A := (extChartAt I α) '' t
  let e := (extChartAt I α).symm ≫ extChartAt I β
  have hA : MeasurableSet A := ht.image_extChartAt α htα
  have hA_target : A ⊆ (extChartAt I α).target :=
    image_mono htα |>.trans (extChartAt I α).image_source_eq_target.subset
  have hA_range : A ⊆ Set.range I := hA_target.trans (extChartAt_target_subset_range α)
  have hA_source : A ⊆ e.source := by
    rintro y ⟨x, hx, rfl⟩
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source, mem_inter_iff, mem_preimage,
      (extChartAt I α).left_inv (htα hx)]
    exact ⟨(extChartAt I α).map_source (htα hx), htβ hx⟩
  have himage : e '' A = (extChartAt I β) '' t := by
    simp only [A, image_image]
    apply image_congr
    intro x hx
    simp only [e, PartialEquiv.trans_apply, (extChartAt I α).left_inv (htα hx)]
  have hderiv : ∀ y ∈ A,
      HasFDerivWithinAt e
        (fderivWithin ℝ ((extChartAt I β) ∘ (extChartAt I α).symm) (Set.range I) y) A y := by
    rintro y ⟨x, hx, rfl⟩
    exact (hasFDerivWithinAt_tangentCoordChange (I := I)
      (mem_inter (htα hx) (htβ hx))).mono hA_range
  -- Change variables to β-coordinates, then use the density's Jacobian transformation law.
  rw [← himage, lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (Module.finBasis ℝ E).addHaar hA hderiv (e.injOn.mono hA_source)]
  apply setLIntegral_congr_fun hA
  rintro y ⟨x, hx, rfl⟩
  have he_apply : e ((extChartAt I α) x) = (extChartAt I β) x := by
    simp only [e, PartialEquiv.trans_apply, (extChartAt I α).left_inv (htα hx)]
  beta_reduce
  rw [he_apply, (extChartAt I α).left_inv (htα hx), (extChartAt I β).left_inv (htβ hx)]
  exact ofReal_chartVolumeDensity_eq_mul_abs_det α β (htα hx) (htβ hx)

/-- The local Riemannian volume measures supplied by two preferred charts agree on their overlap.
This is the cocycle condition needed to descend the local coordinate measures to the manifold. -/
theorem chartRiemannianVolume_restrict_overlap
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (α β : M) :
    (chartRiemannianVolume (I := I) α).restrict
        ((extChartAt I α).source ∩ (extChartAt I β).source) =
      (chartRiemannianVolume (I := I) β).restrict
        ((extChartAt I α).source ∩ (extChartAt I β).source) := by
  let U := (extChartAt I α).source ∩ (extChartAt I β).source
  have hU : MeasurableSet U :=
    (isOpen_extChartAt_source α).measurableSet.inter (isOpen_extChartAt_source β).measurableSet
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
    chartRiemannianVolume_apply α (hs.inter hU),
    chartRiemannianVolume_apply β (hs.inter hU)]
  have hsα : (s ∩ U) ∩ (extChartAt I α).source = s ∩ U :=
    inter_eq_left.mpr (inter_subset_right.trans inter_subset_left)
  have hsβ : (s ∩ U) ∩ (extChartAt I β).source = s ∩ U :=
    inter_eq_left.mpr (inter_subset_right.trans inter_subset_right)
  rw [hsα, hsβ]
  exact setLIntegral_chartVolumeDensity_image_eq α β (hs.inter hU)
    (inter_subset_right.trans inter_subset_left) (inter_subset_right.trans inter_subset_right)

omit [MeasurableSpace M] [BorelSpace M] in
open InnerProductSpace in
/-- **Orthonormal coordinates at the chart centre.** Let `L` carry the metric at `α`, read through
the tangent chart at `α`, to the inner product of a Euclidean space `F`. Then `L` carries the
coordinate measure to the volume of `F` divided by the chart density at `α`. -/
theorem map_addHaar_eq_chartVolumeDensity_inv_smul_volume {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (α : M)
    (L : E ≃L[ℝ] F)
    (hL : ∀ v w : E, ⟪L v, L w⟫_ℝ = ⟪(trivializationAt E (TangentSpace I) α).symmL ℝ α v,
      (trivializationAt E (TangentSpace I) α).symmL ℝ α w⟫_ℝ) :
    Measure.map L (Module.finBasis ℝ E).addHaar =
      (chartVolumeDensity (I := I) α α)⁻¹.toNNReal • volume := by
  set b := Module.finBasis ℝ E
  set b' := b.map L.toLinearEquiv
  set o := (stdOrthonormalBasis ℝ F).reindex (finCongr L.toLinearEquiv.finrank_eq.symm)
  set d := o.toBasis.det b'
  -- The chart Gram matrix at `α` is the Gram matrix of `b'`, whose determinant is the square of
  -- the determinant of `b'` in an orthonormal basis.
  have hgram : chartGramMatrix (I := I) α α = Matrix.gram ℝ b' := by
    ext i j
    simp only [chartGramMatrix_apply, chartLocalFrame_eq_symmL, Matrix.gram_apply, b',
      Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv, hL, b]
  have hρ : chartVolumeDensity (I := I) α α = |d| := by
    rw [chartVolumeDensity_def, hgram, Matrix.gram_eq_conjTranspose_mul o, Matrix.det_mul,
      Matrix.det_conjTranspose]
    simp only [RCLike.star_def, conj_trivial, d, Module.Basis.det_apply]
    rw [← sq, Real.sqrt_sq_eq_abs]
    congr 2
  have hd : d ≠ 0 := (o.toBasis.isUnit_det b').ne_zero
  -- The volume of the parallelepiped spanned by `b'` is `|d|`.
  have hvol : volume (parallelepiped ℝ b') = ENNReal.ofReal |d| := by
    rw [← o.addHaar_eq_volume, Measure.addHaar_parallelepiped]
  rw [Module.Basis.map_addHaar, Module.Basis.addHaar_eq_iff, smul_apply,
    Module.Basis.coe_parallelepiped, hvol, hρ]
  -- The scalar `|d|⁻¹.toNNReal` acts on `ℝ≥0∞` as `ENNReal.ofReal |d|⁻¹`.
  change ENNReal.ofReal |d|⁻¹ * ENNReal.ofReal |d| = 1
  rw [← ENNReal.ofReal_mul (by positivity)]
  simp [hd]

omit [MeasurableSpace M] [BorelSpace M] in
/-- Coordinates at `p` which are orthonormal for the metric at `p`: a continuous linear
equivalence `L` of the model space with Euclidean space, matching the metric at `p` through an
isometry `O` of the tangent space, and carrying the coordinate Haar measure to the Euclidean
volume divided by the chart density at `p`. -/
theorem exists_equiv_map_addHaar_eq_smul_volume (p : M) :
    ∃ L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
      (∃ O : TangentSpace I p ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
        ∀ ξ : TangentSpace I p,
          L ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p ξ) = O ξ) ∧
      @Measure.map E _ _ (WithLp.measurableSpace 2 (Fin (Module.finrank ℝ E) → ℝ)) L
          (Module.finBasis ℝ E).addHaar =
        (chartVolumeDensity (I := I) p p)⁻¹.toNNReal • volume := by
  set e := trivializationAt E (TangentSpace I) p
  have hp : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  let O : TangentSpace I p ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (stdOrthonormalBasis ℝ (TangentSpace I p)).repr
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (e.continuousLinearEquivAt ℝ p hp).symm.trans O.toContinuousLinearEquiv
  have hLapp (w : E) : L w = O (e.symmL ℝ p w) := by
    simp [L, e.symm_continuousLinearEquivAt_eq hp]
  refine ⟨L, ⟨O, fun ξ ↦ by rw [hLapp, e.symmL_continuousLinearMapAt hp]⟩, ?_⟩
  exact map_addHaar_eq_chartVolumeDensity_inv_smul_volume p L fun v w ↦ by
    rw [hLapp, hLapp, O.inner_map_map]

end TauCeti
