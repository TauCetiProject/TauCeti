/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ExtChartAt
public import TauCeti.Geometry.Manifold.ExtChartAt.Measure
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfCoordinates
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Geometry.Manifold.ExtChartAt.CoordChange
import TauCeti.Geometry.Manifold.ExtChartAt.Integral
import TauCeti.Geometry.Manifold.Measure.Chart
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Riemannian volume in a chart

A continuous Riemannian metric determines a measure locally by weighting coordinate Lebesgue
measure with the positive square root of the metric Gram determinant. This file constructs that
measure on the source of each preferred manifold chart and proves that the resulting measures
agree on chart overlaps. The compatibility theorem is the descent input for assembling the
Riemannian volume measure on the whole manifold.

The coordinate Lebesgue measure is `Module.finBasis ℝ E |>.addHaar`, matching the basis used by
`TauCeti.chartVolumeDensity`. The overlap proof applies the shared coordinate change-of-variables
formula to the extended chart transition and uses
`TauCeti.chartVolumeDensity_symm_apply_changeChart_fderivWithin` for its Jacobian factor.

The construction works without an orientation and for manifolds with boundary or corners. It
follows J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
Proposition 2.44.

## Main definitions

* `TauCeti.chartRiemannianVolume`: the Riemannian volume measure supplied by one preferred chart.

## Main results

* `TauCeti.continuousOn_chartVolumeDensity_extChartAt_symm`: the chart density of a continuous
  metric, read in coordinates, is continuous on the chart target.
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
  (chartAt H α).localChartMeasure I (Module.finBasis ℝ E).addHaar
    (chartVolumeDensityData (I := I) α).toFun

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
  set d := chartVolumeDensityData (I := I) α
  have hA : MeasurableSet ((extChartAt I α) '' (s ∩ (extChartAt I α).source)) :=
    (hs.inter (isOpen_extChartAt_source α).measurableSet).image_extChartAt α inter_subset_right
  have hAt : (extChartAt I α) '' (s ∩ (extChartAt I α).source) ⊆ (extChartAt I α).target :=
    (extChartAt I α).image_source_eq_target.subset.trans' (image_mono inter_subset_right)
  have h := (chartAt H α).setLIntegral_localChartMeasure I (Module.finBasis ℝ E).addHaar hs
    d.measurable_toFun.aemeasurable
    ((ae_restrict_iff' (by simpa only [extChartAt_eq_extend, (chartAt H α).extend_source] using
      hA)).2 (Filter.Eventually.of_forall fun y hy ↦ by
      rw [d.eq_on_target (hAt (by simpa only [extChartAt_eq_extend,
        (chartAt H α).extend_source] using hy))]
      exact ENNReal.ofReal_lt_top)) φ
  have h' : ∫⁻ x in s, φ x ∂chartRiemannianVolume (I := I) α =
      ∫⁻ y in (extChartAt I α) '' (s ∩ (extChartAt I α).source),
        d.toFun y * φ ((extChartAt I α).symm y) ∂(Module.finBasis ℝ E).addHaar := by
    simpa only [chartRiemannianVolume, extChartAt_eq_extend, (chartAt H α).extend_source] using h
  refine h'.trans (setLIntegral_congr_fun hA fun y hy ↦ ?_)
  rw [d.eq_on_target (hAt hy)]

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
  set d := chartVolumeDensityData (I := I) α
  have hA : MeasurableSet ((extChartAt I α) '' (s ∩ (extChartAt I α).source)) :=
    (hs.inter (isOpen_extChartAt_source α).measurableSet).image_extChartAt α inter_subset_right
  have hAt : (extChartAt I α) '' (s ∩ (extChartAt I α).source) ⊆ (extChartAt I α).target :=
    (extChartAt I α).image_source_eq_target.subset.trans' (image_mono inter_subset_right)
  have h := (chartAt H α).setIntegral_localChartMeasure I (Module.finBasis ℝ E).addHaar hs
    d.measurable_toFun.aemeasurable
    ((ae_restrict_iff' (by simpa only [extChartAt_eq_extend, (chartAt H α).extend_source] using
      hA)).2 (Filter.Eventually.of_forall fun y hy ↦ by
      rw [d.eq_on_target (hAt (by simpa only [extChartAt_eq_extend,
        (chartAt H α).extend_source] using hy))]
      exact ENNReal.ofReal_lt_top)) φ
  have h' : ∫ x in s, φ x ∂chartRiemannianVolume (I := I) α =
      ∫ y in (extChartAt I α) '' (s ∩ (extChartAt I α).source),
        (d.toFun y).toReal • φ ((extChartAt I α).symm y) ∂(Module.finBasis ℝ E).addHaar := by
    simpa only [chartRiemannianVolume, extChartAt_eq_extend, (chartAt H α).extend_source] using h
  refine h'.trans (setIntegral_congr_fun hA fun y hy ↦ ?_)
  rw [d.eq_on_target (hAt hy), ENNReal.toReal_ofReal (chartVolumeDensity_nonneg _ _)]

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
  have himage : e '' (s ∩ e.source) = e '' s := by
    rw [inter_eq_left.mpr hsub']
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
  rw [chartRiemannianVolume_apply α hs.measurableSet, himage, heq,
    setLIntegral_pos_iff d.measurable_toFun]
  have hsupport : e '' s ⊆ Function.support d.toFun := by
    rintro _ ⟨z, hz, rfl⟩
    apply Function.mem_support.mpr
    rw [d.eq_on_target (e.map_source (hsub' hz))]
    dsimp only
    rw [e.left_inv (hsub' hz)]
    exact (ENNReal.ofReal_pos.mpr (chartVolumeDensity_pos α (by
      rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I α]
      exact hsub' hz))).ne'
  rwa [inter_eq_right.mpr hsupport]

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
      chartRiemannianVolume (I := I) α :=
  (chartAt H α).restrict_source_localChartMeasure I _ _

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
  let A := (extChartAt I α) '' t
  have hA : MeasurableSet A := ht.image_extChartAt α htα
  have hA_source : A ⊆ (I.extendCoordChange (chartAt H α) (chartAt H β)).source := by
    rintro _ ⟨x, hx, rfl⟩
    exact I.extend_mem_extendCoordChange_source
      (extChartAt_source (I := I) α ▸ htα hx) (extChartAt_source (I := I) β ▸ htβ hx)
  have himage : I.extendCoordChange (chartAt H α) (chartAt H β) '' A = (extChartAt I β) '' t := by
    simp only [A, image_image, extChartAt_eq_extend]
    exact image_congr fun x hx ↦
      I.extendCoordChange_extend (extChartAt_source (I := I) α ▸ htα hx)
  rw [← himage, I.setLIntegral_extendCoordChange (Module.finBasis ℝ E).addHaar
    (IsManifold.chart_mem_maximalAtlas α) (IsManifold.chart_mem_maximalAtlas β) hA hA_source]
  refine setLIntegral_congr_fun hA fun y hy ↦ ?_
  rcases hy with ⟨x, hx, rfl⟩
  have hxα' : x ∈ (chartAt H α).source := extChartAt_source (I := I) α ▸ htα hx
  have htr : I.extendCoordChange (chartAt H α) (chartAt H β) (extChartAt I α x) =
      extChartAt I β x := by
    rw [extChartAt_eq_extend, I.extendCoordChange_extend hxα', ← extChartAt_eq_extend]
  rw [htr, (extChartAt I α).left_inv (htα hx), (extChartAt I β).left_inv (htβ hx)]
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
  have hvol : volume (parallelepiped b') = ENNReal.ofReal |d| := by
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
