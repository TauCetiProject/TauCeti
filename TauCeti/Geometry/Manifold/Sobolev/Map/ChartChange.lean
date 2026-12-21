/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.FirstOrder
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.Chart.TangentHom
import TauCeti.Analysis.Sobolev.Local.FirstOrder.ChainRule
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred

/-!
# Weak derivatives in charts under changes of chart

Let `X` be a `C¹` manifold modelled on a finite-dimensional real space `E` with Haar `volume`, and
`u : X → M` a map into a manifold `M` with a family `du x : T_xX →L[ℝ] T_{u x}M`. The chart
expression of `du` in charts `φ` of `X` and `ψ` of `M` is `TauCeti.chartTangentHom J I φ ψ u du`.
This file shows that the property of being a weak derivative of the chart representative
`ψ.extend I ∘ u ∘ (φ.extend J).symm` is preserved by changing the source chart and by
postcomposing with a `C¹` map read in target charts, and that membership of a continuous
representative in the Euclidean class `W^{1,p}_loc` is preserved by the same postcomposition.

## Main declarations

* `TauCeti.hasWeakFDerivOn_comp_chart_transition`: change of source chart, by the change of
  variables along the transition map.
* `TauCeti.hasWeakFDerivOn_extend_comp`: the weak chain rule in charts, for a continuous
  representative and a boundaryless target.
* `TauCeti.memW1pLoc_extend_comp`: the same postcomposition for the Euclidean class `W^{1,p}_loc`.
-/

public section

open Function MeasureTheory Set TopologicalSpace
open scoped ENNReal Manifold

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {H' : Type*} [TopologicalSpace H'] {X : Type*} [TopologicalSpace X] [ChartedSpace H' X]
  {J : ModelWithCorners ℝ E H'}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {H'' : Type*} [TopologicalSpace H''] {I' : ModelWithCorners ℝ F' H''}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H'' N]
  {u : X → M} {du : ∀ x : X, TangentSpace J x →L[ℝ] TangentSpace I (u x)}

/-- **Change of source chart.** If the chart expression of `du` in charts `φ` of `X` and `ψ` of `M`
is a weak derivative of the representative `ψ.extend I ∘ u ∘ (φ.extend J).symm` on `U`, and `φ'` is
another chart of the `C¹` maximal atlas of `X`, then the chart expression of `du` in `φ'` and `ψ`
is a weak derivative of the representative in these charts on every open `W` inside the interior
of the overlap that the transition map `φ.extend J ∘ (φ'.extend J).symm` sends into `U`. -/
theorem hasWeakFDerivOn_comp_chart_transition
    {φ φ' : OpenPartialHomeomorph X H'} (hφ : φ ∈ IsManifold.maximalAtlas J 1 X)
    (hφ' : φ' ∈ IsManifold.maximalAtlas J 1 X) (ψ : OpenPartialHomeomorph M H) {U W : Opens E}
    (hU : HasWeakFDerivOn volume U (ψ.extend I ∘ u ∘ (φ.extend J).symm)
      (chartTangentHom J I φ ψ u du))
    (hW : (W : Set E) ⊆ interior ((φ'.extend J).target ∩ (φ'.extend J).symm ⁻¹' φ.source))
    (hmaps : MapsTo (φ.extend J ∘ (φ'.extend J).symm) W U) :
    HasWeakFDerivOn volume W (ψ.extend I ∘ u ∘ (φ'.extend J).symm)
      (chartTangentHom J I φ' ψ u du) := by
  have hsrc : (W : Set E) ⊆ (J.extendCoordChange φ' φ).source := by
    rw [ModelWithCorners.extendCoordChange, PartialEquiv.trans_source, PartialEquiv.symm_source,
      φ.extend_source]; exact hW.trans interior_subset
  refine ((hU.comp_contDiffOn_diffeo ((J.contDiffOn_extendCoordChange hφ' hφ).mono hsrc)
    (fun w hw ↦ J.det_fderiv_extendCoordChange_ne_zero one_ne_zero hφ' hφ (hW hw))
    hmaps).congr_ae ?_).congr_ae_deriv ?_
  · filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with w hw
    simp only [Function.comp_apply, ModelWithCorners.extendCoordChange, PartialEquiv.trans_apply,
      φ.extend_left_inv (interior_subset (hW hw)).2]
  · filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with w hw
    exact chartTangentHom_comp_fderiv_transition hφ hφ' ψ du (hW hw)

omit [ChartedSpace H M] in
/-- If `v` maps the points of `W` into `ψ.source ∩ s`, then `ψ.extend I ∘ v` maps them into the
part of the target of `ψ.extend I` over `s`. -/
private theorem mapsTo_extend_comp {α : Type*} {ψ : OpenPartialHomeomorph M H} {s : Set M}
    {v : α → M} {W : Set α} (hmaps : MapsTo v W (ψ.source ∩ s)) :
    MapsTo (ψ.extend I ∘ v) W ((ψ.extend I).target ∩ (ψ.extend I).symm ⁻¹' s) :=
  (ψ.extend I).image_source_inter_eq' s ▸ (mapsTo_image _ _).comp (ψ.extend_source (I := I) ▸ hmaps)

/-- **Weak chain rule in charts.** Let `M` be boundaryless, `ψ` and `ψ'` charts of the `C¹`
maximal atlases of `M` and `N`, and `f : M → N` a map that is `C¹` on an open set `t`. If the
chart expression of `du` in charts `φ` of `X` and `ψ` is a weak derivative of the continuous
representative `ψ.extend I ∘ u ∘ (φ.extend J).symm` on `W`, and `u` maps the points of `W` into
`ψ.source ∩ t` with images in `ψ'.source` under `f`, then the chart expression of
`x ↦ mfderiv f (u x) ∘ du x` in `φ` and `ψ'` is a weak derivative of the representative of
`f ∘ u` on `W`. -/
theorem hasWeakFDerivOn_extend_comp [I.Boundaryless] [CompleteSpace F']
    {φ : OpenPartialHomeomorph X H'} {ψ : OpenPartialHomeomorph M H}
    (hψ : ψ ∈ IsManifold.maximalAtlas I 1 M) {ψ' : OpenPartialHomeomorph N H''}
    (hψ' : ψ' ∈ IsManifold.maximalAtlas I' 1 N) {f : M → N} {t : Set M}
    (hf : ContMDiffOn I I' 1 f t) (ht : IsOpen t) {W : Opens E}
    (hW : HasWeakFDerivOn volume W (ψ.extend I ∘ u ∘ (φ.extend J).symm)
      (chartTangentHom J I φ ψ u du))
    (huc : ContinuousOn (ψ.extend I ∘ u ∘ (φ.extend J).symm) W)
    (hmaps : MapsTo (u ∘ (φ.extend J).symm) W (ψ.source ∩ (t ∩ f ⁻¹' ψ'.source))) :
    HasWeakFDerivOn volume W (ψ'.extend I' ∘ (f ∘ u) ∘ (φ.extend J).symm)
      (chartTangentHom J I' φ ψ' (f ∘ u) (fun x ↦ (mfderiv I I' f (u x)).comp (du x))) := by
  refine ((hW.contDiffOn_comp huc
    (ψ.isOpen_extend_target_inter_preimage
      (hf.continuousOn.isOpen_inter_preimage ht ψ'.open_source))
    (ψ.contDiffOn_extend_comp hψ hψ' hf) (mapsTo_extend_comp hmaps)).congr_ae ?_).congr_ae_deriv ?_
  · filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with w hw
    exact congrArg (ψ'.extend I' ∘ f) (ψ.extend_left_inv (I := I) (hmaps hw).1)
  · filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with w hw
    exact fderiv_extend_comp_chartTangentHom hψ hψ' hf ht du (hmaps hw)

omit [ChartedSpace H' X] in
/-- **Postcomposition in charts.** Let `M` be boundaryless, `ψ` and `ψ'` charts of the `C¹`
maximal atlases of `M` and `N`, and `f : M → N` a map that is `C¹` on an open set `t`. If the
continuous representative `ψ.extend I ∘ u ∘ (φ.extend J).symm` is in the Euclidean class
`W^{1,p}_loc` on `W`, and `u` maps the points of `W` into `ψ.source ∩ t` with images in
`ψ'.source` under `f`, then the representative of `f ∘ u` in `φ` and `ψ'` is in the Euclidean
class `W^{1,p}_loc` on `W`. -/
theorem memW1pLoc_extend_comp [I.Boundaryless] [CompleteSpace F']
    {φ : OpenPartialHomeomorph X H'} {ψ : OpenPartialHomeomorph M H}
    (hψ : ψ ∈ IsManifold.maximalAtlas I 1 M) {ψ' : OpenPartialHomeomorph N H''}
    (hψ' : ψ' ∈ IsManifold.maximalAtlas I' 1 N) {f : M → N} {t : Set M}
    (hf : ContMDiffOn I I' 1 f t) (ht : IsOpen t) {p : ℝ≥0∞} {W : Opens E}
    (hW : MemW1pLoc p W (ψ.extend I ∘ u ∘ (φ.extend J).symm))
    (huc : ContinuousOn (ψ.extend I ∘ u ∘ (φ.extend J).symm) W)
    (hmaps : MapsTo (u ∘ (φ.extend J).symm) W (ψ.source ∩ (t ∩ f ⁻¹' ψ'.source))) :
    MemW1pLoc p W (ψ'.extend I' ∘ (f ∘ u) ∘ (φ.extend J).symm) :=
  (hW.contDiffOn_comp huc
    (ψ.isOpen_extend_target_inter_preimage
      (hf.continuousOn.isOpen_inter_preimage ht ψ'.open_source))
    (ψ.contDiffOn_extend_comp hψ hψ' hf) (mapsTo_extend_comp hmaps)).congr fun _ hw ↦
    (congrArg (ψ'.extend I' ∘ f) (ψ.extend_left_inv (I := I) (hmaps hw).1)).symm

end TauCeti
