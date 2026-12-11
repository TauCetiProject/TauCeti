/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure.Chart.MeasurableMFDeriv
public import TauCeti.Geometry.Manifold.Sobolev.LocalMap.WeakDeriv.Basic
public import TauCeti.Geometry.Manifold.Sobolev.Map
public import TauCeti.Geometry.Manifold.Sobolev.WeakDifferential
public import Mathlib.Geometry.Manifold.IsManifold.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.Measure.Atlas
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.Sobolev.LocalMap.WeakDeriv.Calculus
import TauCeti.Geometry.Manifold.Sobolev.Map.Atlas

/-!
# The weak differential of a Sobolev map between manifolds

Let `M` and `N` be manifolds modelled on real normed spaces `E` and `E'`, and `f : M → N`. A family
`Df x : T_xM →L[ℝ] T_{f x}N` is a *weak differential* of `f`, `TauCeti.HasWeakMFDerivMap I J f Df`,
when for every `x` the chart expression `y ↦ dψ ∘ Df (φ⁻¹ y) ∘ dφ⁻¹_y` of `Df`
(`TauCeti.chartTangentHom`), for the preferred charts `φ` at `x` and `ψ` at `f x`, is a weak
derivative (`TauCeti.HasWeakFDerivOn`) of the chart representative `writtenInExtChartAt I J x f` on
`TauCeti.chartDomain I J f x`, for the measure `volume` on the model. No metric enters, and no
measure on `N`. For a normed space seen as a manifold over itself as target, these are the weak
differentials of functions on `M` (`TauCeti.hasWeakMFDerivMap_modelWithCornersSelf_iff`).
The name `TauCeti.HasWeakMFDeriv` is used by the weak differential of a map from a Riemann surface.

For a manifold modelled on a finite-dimensional space with Haar `volume`:

* changing `Df` on a null set of `M` (`TauCeti.Manifold.ae`) gives a weak differential
  (`TauCeti.HasWeakMFDerivMap.congr_ae_deriv`), and two weak differentials of a continuous map agree
  almost everywhere (`TauCeti.HasWeakMFDerivMap.ae_eq`), also on manifolds with boundary;
* a `C¹` map has the weak differential `mfderiv` (`ContMDiff.hasWeakMFDerivMap_mfderiv`).

For boundaryless `C¹` manifolds `M` and `N`, `M` modelled on a finite-dimensional space and `N` on a
Banach space, and continuous `f`:

* the chart expression of a weak differential in any charts `e` and `e'` of the `C¹` maximal
  atlases is a weak derivative of the representative `e'.extend J ∘ f ∘ (e.extend I).symm`
  (`TauCeti.HasWeakMFDerivMap.hasWeakFDerivOn_extend_comp_extend_symm`), and it suffices to test
  the charts of any two atlases (`TauCeti.hasWeakMFDerivMap_iff_of_iUnion_source_eq_univ`). The
  target charts change by the weak chain rule for continuous maps
  (`TauCeti.hasWeakFDerivOn_extend_comp`), the source charts by the change of variables
  (`TauCeti.hasWeakFDerivOn_comp_chart_transition`);
* a weak differential is chart measurable (`TauCeti.HasWeakMFDerivMap.isChartMeasurableMFDeriv`);
* on a second-countable `M`, every member of `W^{1,p}_loc(M, N)` has a weak differential
  (`TauCeti.IsSobolevMap.exists_hasWeakMFDerivMap`), whose chart expressions are locally `Lᵖ`
  (`TauCeti.IsSobolevMap.memLpLoc_chartTangentHom`). Weak derivatives of the representatives over
  countably many pairs of charts are read back on `M` through the chart derivatives, one pair at
  each point, and agree almost everywhere with each other by uniqueness. Conversely, a continuous
  map with a weak differential whose chart expressions are locally `Lᵖ` is in `W^{1,p}_loc(M, N)`
  (`TauCeti.isSobolevMap_iff_exists_hasWeakMFDerivMap`).

## References

* A. Convent, J. Van Schaftingen, *Intrinsic colocal weak derivatives and Sobolev spaces between
  manifolds*, Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) 16 (2016), §1.1.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Manifold Topology

namespace TauCeti

variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] {f : M → N}
  {Df Df' : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)}

variable (I J) in
/-- `Df` is a weak differential of `f : M → N`: for every `x`, the chart expression
`y ↦ dψ ∘ Df (φ⁻¹ y) ∘ dφ⁻¹_y` (`TauCeti.chartTangentHom`) in the preferred charts `φ` at `x` and
`ψ` at `f x` is a weak derivative of the chart representative `writtenInExtChartAt I J x f` on
`TauCeti.chartDomain I J f x`, for the measure `volume` on the model. -/
def HasWeakMFDerivMap (f : M → N) (Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)) :
    Prop :=
  ∀ x : M, HasWeakFDerivOn volume (chartDomain I J f x) (writtenInExtChartAt I J x f)
    (chartTangentHom I J (chartAt H x) (chartAt H' (f x)) f Df)

/-- Unfolding characterization of `HasWeakMFDerivMap`. -/
theorem hasWeakMFDerivMap_iff : HasWeakMFDerivMap I J f Df ↔ ∀ x : M,
    HasWeakFDerivOn volume (chartDomain I J f x) (writtenInExtChartAt I J x f)
      (chartTangentHom I J (chartAt H x) (chartAt H' (f x)) f Df) :=
  Iff.rfl

/-- The defining condition of `HasWeakMFDerivMap` at `x`, written with the charts `chartAt H x`
and `chartAt H' (f x)` of the maximal atlases. -/
private theorem hasWeakFDerivOn_chartDomain_iff (x : M) :
    HasWeakFDerivOn volume (chartDomain I J f x) (writtenInExtChartAt I J x f)
        (chartTangentHom I J (chartAt H x) (chartAt H' (f x)) f Df) ↔
      HasWeakFDerivOn volume ⟨interior (((chartAt H x).extend I).target ∩
          ((chartAt H x).extend I).symm ⁻¹' (f ⁻¹' (chartAt H' (f x)).source)), isOpen_interior⟩
        ((chartAt H' (f x)).extend J ∘ f ∘ ((chartAt H x).extend I).symm)
        (chartTangentHom I J (chartAt H x) (chartAt H' (f x)) f Df) := by
  rw [show chartDomain I J f x = ⟨_, isOpen_interior⟩ from Opens.ext coe_chartDomain]
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_source]

/-- **Normed targets.** For a normed space `E'` seen as a manifold over itself, `Df` is a weak
differential of the map `f : M → E'` exactly when it is a weak differential of `f` as a function
(`TauCeti.HasWeakMFDerivFun`). -/
theorem hasWeakMFDerivMap_modelWithCornersSelf_iff [OpensMeasurableSpace E] {f : M → E'}
    {Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace 𝓘(ℝ, E') (f x)} :
    HasWeakMFDerivMap I 𝓘(ℝ, E') f Df ↔ HasWeakMFDerivFun I f Df := by
  refine hasWeakMFDerivMap_iff.trans (Iff.trans (forall_congr' fun x ↦ ?_)
    hasWeakMFDerivFun_iff.symm)
  have hΩ : chartDomain I 𝓘(ℝ, E') f x = ⟨interior (extChartAt I x).target, isOpen_interior⟩ :=
    Opens.ext (by simp only [coe_chartDomain, extChartAt_model_space_eq_id,
      PartialEquiv.refl_source, preimage_univ, inter_univ, Opens.coe_mk])
  have hrep : writtenInExtChartAt I 𝓘(ℝ, E') x f = f ∘ (extChartAt I x).symm := by
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp]
  -- On the interior of the chart target, the two chart expressions of `Df` agree.
  have hD : ∀ y ∈ interior (extChartAt I x).target,
      chartTangentHom I 𝓘(ℝ, E') (chartAt H x) (chartAt E' (f x)) f Df y =
        chartWeakMFDeriv I (chartAt H x) Df y := fun y hy ↦ by
    have hexF : ⇑((chartAt E' (f x)).extend 𝓘(ℝ, E')) = fun z : E' ↦ z := by ext; simp
    refine Eq.trans ?_ (chartWeakMFDeriv_apply (chartAt H x) y).symm
    rw [chartTangentHom_apply, hexF, mvfderiv_eq_fderiv, fderiv_fun_id,
      mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1
        (interior_mono (extChartAt_target_subset_range x) hy))]
    -- What remains are the identity and the `NormedSpace.fromTangentSpace` casts, which are the
    -- identity by definition, as in `TauCeti.chartWeakMFDeriv_eq_chartTangentHom`.
    rfl
  rw [hΩ, hrep]
  have hae := ae_restrict_of_forall_mem (μ := volume) isOpen_interior.measurableSet hD
  exact ⟨fun h ↦ h.congr_ae_deriv hae, fun h ↦ h.congr_ae_deriv (hae.mono fun _ h ↦ h.symm)⟩

/-! ### Almost-everywhere properties and `C¹` maps -/

section AE

variable [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [IsManifold I 1 M]

/-- Changing a weak differential on a null set of `M` gives a weak differential. -/
theorem HasWeakMFDerivMap.congr_ae_deriv (h : HasWeakMFDerivMap I J f Df)
    (hae : ∀ᶠ x in Manifold.ae I M, Df x = Df' x) : HasWeakMFDerivMap I J f Df' := fun x ↦ by
  have hae' := Manifold.ae_extend_of_ae hae (IsManifold.chart_mem_maximalAtlas x) volume
  refine (h x).congr_ae_deriv
    ((ae_restrict_iff' (chartDomain I J f x).isOpen.measurableSet).2 ?_)
  filter_upwards [hae'] with y hy hyΩ
  exact chartTangentHom_congr (hy (chartDomain_subset hyΩ).1)

/-- **Uniqueness.** On a `C¹` manifold, possibly with boundary, two weak differentials of a
continuous map agree almost everywhere. -/
theorem HasWeakMFDerivMap.ae_eq [IsManifold J 1 N] (hf : Continuous f)
    (h : HasWeakMFDerivMap I J f Df) (h' : HasWeakMFDerivMap I J f Df') :
    ∀ᶠ x in Manifold.ae I M, Df x = Df' x := by
  refine Manifold.ae_iff.2 <| isNullSet_iff_forall_exists_nhds.2 fun x _ ↦
    ⟨(chartAt H x).source ∩ f ⁻¹' (chartAt H' (f x)).source,
      ((chartAt H x).open_source.inter ((chartAt H' (f x)).open_source.preimage hf)).mem_nhds
        ⟨mem_chart_source H x, mem_chart_source H' (f x)⟩, ?_⟩
  refine isNullSet_of_measure_extend_image_eq_zero (inter_subset_right.trans inter_subset_left)
    (IsManifold.chart_mem_maximalAtlas x) volume ?_
  have hae := (ae_restrict_iff' (chartDomain I J f x).isOpen.measurableSet).1 ((h x).ae_eq (h' x))
  -- The set on which the chart expressions are compared differs from its interior by a null set.
  have hbd := (chartAt H x).measure_diff_interior_extend_eq_zero (I := I)
    ((chartAt H' (f x)).open_source.preimage hf) volume
  refine measure_mono_null ?_ (measure_union_null (ae_iff.1 hae) hbd)
  rintro _ ⟨z, ⟨hz, hzs, hzf⟩, rfl⟩
  have hzs' : z ∈ ((chartAt H x).extend I).source := by rwa [OpenPartialHomeomorph.extend_source]
  have hzt := ((chartAt H x).extend I).map_source hzs'
  have hleft := ((chartAt H x).extend I).left_inv hzs'
  refine or_iff_not_imp_right.2 fun hy' hne ↦ hz ?_
  have hy : (chartAt H x).extend I z ∈ chartDomain I J f x := by
    rw [← SetLike.mem_coe, coe_chartDomain, extChartAt_source]
    refine not_not.1 fun hy ↦ hy' ⟨⟨hzt, ?_⟩, hy⟩
    rw [mem_preimage, hleft]
    exact hzf
  -- The chart expressions agree at the chart image of `z`, so `Df z = Df' z`.
  have key := (chartTangentHom_eq_iff (IsManifold.chart_mem_maximalAtlas x)
    (IsManifold.chart_mem_maximalAtlas (f x)) hzt (by rw [hleft]; exact hzf)).1 (hne hy)
  rwa [hleft] at key

/-- A `C¹` map has the weak differential `mfderiv`. -/
theorem _root_.ContMDiff.hasWeakMFDerivMap_mfderiv [IsManifold J 1 N] [CompleteSpace E']
    (hf : ContMDiff I J 1 f) : HasWeakMFDerivMap I J f (fun x ↦ mfderiv I J f x) := fun x ↦ by
  -- The representative is `C¹` on `chartDomain`, with derivative the chart expression of
  -- `mfderiv f` by the chain rule.
  have hC1 : ContDiffOn ℝ 1 (writtenInExtChartAt I J x f) (chartDomain I J f x) :=
    ((contMDiff_iff.1 hf).2 x (f x)).mono chartDomain_subset
  refine hC1.hasWeakFDerivOn_fderiv.congr_ae_deriv
    ((ae_restrict_iff' (chartDomain I J f x).isOpen.measurableSet).2 (.of_forall fun y hy ↦ ?_))
  have hy' := chartDomain_subset hy
  rw [SetLike.mem_coe, mem_chartDomain] at hy
  exact (chartTangentHom_mfderiv (IsManifold.chart_mem_maximalAtlas x)
    (IsManifold.chart_mem_maximalAtlas (f x)) (interior_mono inter_subset_left hy)
    (by rw [← extChartAt_source (I := J)]; exact hy'.2) (hf.mdifferentiableAt one_ne_zero)).symm

/-- The identity of a manifold has the weak differential `id`. -/
theorem hasWeakMFDerivMap_id :
    HasWeakMFDerivMap I I (id : M → M) fun x ↦ ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  simpa only [mfderiv_id] using contMDiff_id.hasWeakMFDerivMap_mfderiv (I := I) (M := M)

end AE

/-! ### Independence of the charts -/

section Atlas

variable [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [I.Boundaryless] [J.Boundaryless] [CompleteSpace E'] {e₁ e₂ : OpenPartialHomeomorph M H}
  {e₁' e₂' : OpenPartialHomeomorph N H'}

/-- **Change of charts.** Let `f` be continuous. If the chart expression of `Df` in charts `e₁` of
`M` and `e₁'` of `N` of the `C¹` maximal atlases is a weak derivative of the representative of `f`
in these charts, then its chart expression in any other charts `e₂` and `e₂'` of the maximal
atlases is a weak derivative of the representative of `f` in `e₂` and `e₂'`, on the part of the
target of `e₂.extend I` that corresponds to points of the source of `e₁` that `f` maps into the
sources of `e₁'` and `e₂'`. -/
theorem hasWeakFDerivOn_extend_comp_extend_symm_of_mem_maximalAtlas (hf : Continuous f)
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I 1 M) (he₂ : e₂ ∈ IsManifold.maximalAtlas I 1 M)
    (he₁' : e₁' ∈ IsManifold.maximalAtlas J 1 N) (he₂' : e₂' ∈ IsManifold.maximalAtlas J 1 N)
    (h : HasWeakFDerivOn volume ⟨interior ((e₁.extend I).target ∩
        (e₁.extend I).symm ⁻¹' (f ⁻¹' e₁'.source)), isOpen_interior⟩
      (e₁'.extend J ∘ f ∘ (e₁.extend I).symm) (chartTangentHom I J e₁ e₁' f Df)) :
    HasWeakFDerivOn volume ⟨(e₂.extend I).target ∩
        (e₂.extend I).symm ⁻¹' (e₁.source ∩ f ⁻¹' (e₁'.source ∩ e₂'.source)),
        e₂.isOpen_extend_target_inter_preimage
          (e₁.open_source.inter ((e₁'.open_source.inter e₂'.open_source).preimage hf))⟩
      (e₂'.extend J ∘ f ∘ (e₂.extend I).symm) (chartTangentHom I J e₂ e₂' f Df) := by
  have hΩ₁ := e₁.isOpen_extend_target_inter_preimage (I := I)
    ((e₁'.open_source.inter e₂'.open_source).preimage hf)
  have hsub : (e₂.extend I).target ∩
      (e₂.extend I).symm ⁻¹' (e₁.source ∩ f ⁻¹' (e₁'.source ∩ e₂'.source)) ⊆
      (e₂.extend I).target ∩ (e₂.extend I).symm ⁻¹' e₁.source := fun y hy ↦ ⟨hy.1, hy.2.1⟩
  -- Change the chart of `N`, on the part of the target of `e₁.extend I` that `f` maps into the
  -- sources of both `e₁'` and `e₂'`, by the weak chain rule along `id : N → N`.
  have hle : (e₁.extend I).target ∩ (e₁.extend I).symm ⁻¹' (f ⁻¹' (e₁'.source ∩ e₂'.source)) ⊆
      interior ((e₁.extend I).target ∩ (e₁.extend I).symm ⁻¹' (f ⁻¹' e₁'.source)) :=
    interior_maximal (fun y hy ↦ ⟨hy.1, hy.2.1⟩) hΩ₁
  have h₁ : HasWeakFDerivOn volume ⟨_, hΩ₁⟩ (e₂'.extend J ∘ f ∘ (e₁.extend I).symm)
      (chartTangentHom I J e₁ e₂' f Df) :=
    (hasWeakFDerivOn_extend_comp he₁' he₂' contMDiffOn_id isOpen_univ (h.mono (Ω' := ⟨_, hΩ₁⟩) hle)
      ((ContinuousOn.extend_comp_extend_symm (s := univ) hf.continuousOn e₁ e₁').mono
        fun y hy ↦ ⟨hy.1, mem_univ _, hy.2.1⟩)
      fun y hy ↦ ⟨hy.2.1, mem_univ _, hy.2.2⟩).congr_ae_deriv
      ((ae_restrict_iff' hΩ₁.measurableSet).2 (.of_forall fun _ _ ↦
        chartTangentHom_congr (by rw [mfderiv_id, ContinuousLinearMap.id_comp])))
  -- Change the chart of `M`, along the transition map `e₁.extend I ∘ (e₂.extend I).symm`.
  refine hasWeakFDerivOn_comp_chart_transition he₁ he₂ e₂' h₁
    (interior_maximal hsub (e₂.isOpen_extend_target_inter_preimage
      (e₁.open_source.inter ((e₁'.open_source.inter e₂'.open_source).preimage hf)))) fun y hy ↦ ?_
  refine ⟨(e₁.extend I).map_source (by rw [e₁.extend_source]; exact hy.2.1), ?_⟩
  rw [mem_preimage, Function.comp_apply, e₁.extend_left_inv hy.2.1]
  exact hy.2.2

/-- **Locality in charts.** Let `f` be continuous, and `e₂`, `e₂'` charts of the `C¹` maximal
atlases of `M` and `N`. If every point of the source of `e₂` that `f` maps into the source of `e₂'`
lies in the source of a chart `e₁` of the maximal atlas of `M`, with its image in the source of a
chart `e₁'` of the maximal atlas of `N`, such that the chart expression of `Df` in `e₁` and `e₁'`
is a weak derivative of the representative of `f`, then the same holds in `e₂` and `e₂'`. -/
theorem hasWeakFDerivOn_extend_comp_extend_symm_of_forall_exists (hf : Continuous f)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I 1 M) (he₂' : e₂' ∈ IsManifold.maximalAtlas J 1 N)
    (h : ∀ x ∈ e₂.source ∩ f ⁻¹' e₂'.source,
      ∃ e₁ ∈ IsManifold.maximalAtlas I 1 M, ∃ e₁' ∈ IsManifold.maximalAtlas J 1 N,
        x ∈ e₁.source ∧ f x ∈ e₁'.source ∧ HasWeakFDerivOn volume ⟨interior ((e₁.extend I).target ∩
          (e₁.extend I).symm ⁻¹' (f ⁻¹' e₁'.source)), isOpen_interior⟩
          (e₁'.extend J ∘ f ∘ (e₁.extend I).symm) (chartTangentHom I J e₁ e₁' f Df)) :
    HasWeakFDerivOn volume ⟨interior ((e₂.extend I).target ∩
        (e₂.extend I).symm ⁻¹' (f ⁻¹' e₂'.source)), isOpen_interior⟩
      (e₂'.extend J ∘ f ∘ (e₂.extend I).symm) (chartTangentHom I J e₂ e₂' f Df) := by
  refine hasWeakFDerivOn_iff_locally.2 fun y hy ↦ ?_
  have hy' := interior_subset hy
  obtain ⟨e₁, he₁, e₁', he₁', hx, hfx, h₁⟩ :=
    h _ ⟨e₂.extend_source (I := I) ▸ (e₂.extend I).map_target hy'.1, hy'.2⟩
  have hΩ₂ := e₂.isOpen_extend_target_inter_preimage (I := I)
    (e₁.open_source.inter ((e₁'.open_source.inter e₂'.open_source).preimage hf))
  exact ⟨⟨_, hΩ₂⟩, ⟨hy'.1, hx, hfx, hy'.2⟩,
    hasWeakFDerivOn_extend_comp_extend_symm_of_mem_maximalAtlas hf he₁ he₂ he₁' he₂' h₁⟩

/-- A weak derivative `g` of the representative of `f` in charts `e₁` and `e₁'`, read back on `M`
as `x ↦ de₁'⁻¹ ∘ g (e₁ x) ∘ de₁_x`, has as chart expression in any other charts `e₂` and `e₂'` a
weak derivative of the representative of `f` in these charts, on the part of the target of
`e₂.extend I` corresponding to points of the source of `e₁` that `f` maps into the sources of `e₁'`
and `e₂'`. -/
private theorem hasWeakFDerivOn_chartTangentHom_readBack (hf : Continuous f)
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I 1 M) (he₂ : e₂ ∈ IsManifold.maximalAtlas I 1 M)
    (he₁' : e₁' ∈ IsManifold.maximalAtlas J 1 N) (he₂' : e₂' ∈ IsManifold.maximalAtlas J 1 N)
    {g : E → E →L[ℝ] E'} (hg : HasWeakFDerivOn volume ⟨interior ((e₁.extend I).target ∩
        (e₁.extend I).symm ⁻¹' (f ⁻¹' e₁'.source)), isOpen_interior⟩
      (e₁'.extend J ∘ f ∘ (e₁.extend I).symm) g) :
    HasWeakFDerivOn volume ⟨(e₂.extend I).target ∩
        (e₂.extend I).symm ⁻¹' (e₁.source ∩ f ⁻¹' (e₁'.source ∩ e₂'.source)),
        e₂.isOpen_extend_target_inter_preimage
          (e₁.open_source.inter ((e₁'.open_source.inter e₂'.open_source).preimage hf))⟩
      (e₂'.extend J ∘ f ∘ (e₂.extend I).symm) (chartTangentHom I J e₂ e₂' f fun x ↦
        mfderivWithin 𝓘(ℝ, E') J (e₁'.extend J).symm (range J) (e₁'.extend J (f x)) ∘L
          g (e₁.extend I x) ∘L mvfderiv I (e₁.extend I) x) :=
  hasWeakFDerivOn_extend_comp_extend_symm_of_mem_maximalAtlas hf he₁ he₂ he₁' he₂'
    (hg.congr_ae_deriv ((ae_restrict_iff' isOpen_interior.measurableSet).2 (.of_forall
      fun _ hz ↦ (chartTangentHom_mfderivWithin_extend_symm_comp he₁ he₁' g
        (interior_subset hz).1 (interior_subset hz).2).symm)))

variable [IsManifold I 1 M] [IsManifold J 1 N]

/-- The chart expression of a weak differential of a continuous map, in any charts `e` and `e'` of
the `C¹` maximal atlases of `M` and `N`, is a weak derivative of the representative
`e'.extend J ∘ f ∘ (e.extend I).symm` on the part of the target of `e.extend I` that `f` maps into
the source of `e'`. -/
theorem HasWeakMFDerivMap.hasWeakFDerivOn_extend_comp_extend_symm (h : HasWeakMFDerivMap I J f Df)
    (hf : Continuous f) {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I 1 M)
    {e' : OpenPartialHomeomorph N H'} (he' : e' ∈ IsManifold.maximalAtlas J 1 N) :
    HasWeakFDerivOn volume ⟨interior ((e.extend I).target ∩
        (e.extend I).symm ⁻¹' (f ⁻¹' e'.source)), isOpen_interior⟩
      (e'.extend J ∘ f ∘ (e.extend I).symm) (chartTangentHom I J e e' f Df) :=
  hasWeakFDerivOn_extend_comp_extend_symm_of_forall_exists hf he he' fun x _ ↦
    ⟨chartAt H x, IsManifold.chart_mem_maximalAtlas x, chartAt H' (f x),
      IsManifold.chart_mem_maximalAtlas (f x), mem_chart_source H x, mem_chart_source H' (f x),
      (hasWeakFDerivOn_chartDomain_iff x).1 (h x)⟩

/-- **Independence of the atlas.** For a continuous map, `Df` is a weak differential exactly when
its chart expression in every pair of charts of the `C¹` maximal atlases is a weak derivative of
the corresponding representative. -/
theorem hasWeakMFDerivMap_iff_forall_mem_maximalAtlas (hf : Continuous f) :
    HasWeakMFDerivMap I J f Df ↔
      ∀ e ∈ IsManifold.maximalAtlas I 1 M, ∀ e' ∈ IsManifold.maximalAtlas J 1 N,
        HasWeakFDerivOn volume ⟨interior ((e.extend I).target ∩
            (e.extend I).symm ⁻¹' (f ⁻¹' e'.source)), isOpen_interior⟩
          (e'.extend J ∘ f ∘ (e.extend I).symm) (chartTangentHom I J e e' f Df) :=
  ⟨fun h _ he _ he' ↦ h.hasWeakFDerivOn_extend_comp_extend_symm hf he he', fun h x ↦
    (hasWeakFDerivOn_chartDomain_iff x).2 <|
      h _ (IsManifold.chart_mem_maximalAtlas x) _ (IsManifold.chart_mem_maximalAtlas (f x))⟩

/-- **Testing on atlases.** If the sources of a family `e` of charts of the `C¹` maximal atlas of
`M` cover `M` and the sources of a family `e'` of charts of the `C¹` maximal atlas of `N` cover
`N`, then for a continuous map, `Df` is a weak differential exactly when its chart expression in
each pair of charts `e i`, `e' j` is a weak derivative of the corresponding representative. -/
theorem hasWeakMFDerivMap_iff_of_iUnion_source_eq_univ (hf : Continuous f) {ι κ : Sort*}
    {e : ι → OpenPartialHomeomorph M H} (he : ∀ i, e i ∈ IsManifold.maximalAtlas I 1 M)
    (hcover : ⋃ i, (e i).source = univ)
    {e' : κ → OpenPartialHomeomorph N H'} (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas J 1 N)
    (hcover' : ⋃ j, (e' j).source = univ) :
    HasWeakMFDerivMap I J f Df ↔ ∀ i j,
      HasWeakFDerivOn volume ⟨interior (((e i).extend I).target ∩
          ((e i).extend I).symm ⁻¹' (f ⁻¹' (e' j).source)), isOpen_interior⟩
        ((e' j).extend J ∘ f ∘ ((e i).extend I).symm) (chartTangentHom I J (e i) (e' j) f Df) := by
  refine (hasWeakMFDerivMap_iff_forall_mem_maximalAtlas hf).trans
    ⟨fun h i j ↦ h _ (he i) _ (he' j), fun h e₂ he₂ e₂' he₂' ↦
      hasWeakFDerivOn_extend_comp_extend_symm_of_forall_exists hf he₂ he₂' fun x _ ↦ ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover ▸ mem_univ x)
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover' ▸ mem_univ (f x))
  exact ⟨e i, he i, e' j, he' j, hi, hj, h i j⟩

/-- A weak differential of a continuous map is chart measurable: its chart expressions, being weak
derivatives, are locally integrable on the open sets where they are read. -/
theorem HasWeakMFDerivMap.isChartMeasurableMFDeriv (h : HasWeakMFDerivMap I J f Df)
    (hf : Continuous f) : IsChartMeasurableMFDeriv I J f Df :=
  isChartMeasurableMFDeriv_iff.2 fun x₀ y₀ ↦ by
  have hset : chartPreimageDomain I J x₀ y₀ f = interior (((chartAt H x₀).extend I).target ∩
      ((chartAt H x₀).extend I).symm ⁻¹' (f ⁻¹' (chartAt H' y₀).source)) := by
    rw [(isOpen_chartPreimageDomain hf x₀ y₀).interior_eq.symm]
    congr 1
    ext y
    simp only [mem_chartPreimageDomain, extChartAt, OpenPartialHomeomorph.extend_source,
      mem_inter_iff, mem_preimage]
  rw [hset]
  exact (h.hasWeakFDerivOn_extend_comp_extend_symm hf (IsManifold.chart_mem_maximalAtlas x₀)
    (IsManifold.chart_mem_maximalAtlas y₀)).locallyIntegrableOn_deriv.aestronglyMeasurable

/-! ### Existence for Sobolev maps -/

variable {p : ℝ≥0∞}

/-- The chart expressions of a weak differential of a member of `W^{1,p}_loc(M, N)`, in any charts
`e` and `e'` of the `C¹` maximal atlases of `M` and `N`, are locally `Lᵖ` on the part of the
target of `e.extend I` that `f` maps into the source of `e'`. -/
theorem IsSobolevMap.memLpLoc_chartTangentHom (hf : IsSobolevMap I J p f)
    (hDf : HasWeakMFDerivMap I J f Df) {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I 1 M) {e' : OpenPartialHomeomorph N H'}
    (he' : e' ∈ IsManifold.maximalAtlas J 1 N) :
    MemLpLoc p (interior ((e.extend I).target ∩ (e.extend I).symm ⁻¹' (f ⁻¹' e'.source)))
      (chartTangentHom I J e e' f Df) volume := by
  obtain ⟨-, g, hg, hgLp⟩ :=
    (memW1pLoc_iff (μ := volume)).1 (hf.memW1pLoc_extend_comp_extend_symm he he')
  exact hgLp.congr_ae (hg.ae_eq (hDf.hasWeakFDerivOn_extend_comp_extend_symm hf.continuous he he'))

/-- **Existence of the weak differential.** On a second-countable manifold, a member of
`W^{1,p}_loc(M, N)` has a weak differential. -/
theorem IsSobolevMap.exists_hasWeakMFDerivMap [SecondCountableTopology M]
    (hf : IsSobolevMap I J p f) :
    ∃ Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x), HasWeakMFDerivMap I J f Df := by
  -- Over a countable family of pairs of preferred charts, at `a` and at `f a`, whose domains cover
  -- `M`, the weak derivative `g a` of the representative is read back on `M` as
  -- `x ↦ dψ_a⁻¹ ∘ g a (φ_a x) ∘ dφ_a x`, using at each point one pair of the family. In the
  -- preferred charts at `x` and `f x`, the chart expression of the reading of `g a` is a weak
  -- derivative of the representative over the domain of the pair `a` (change of charts), so it
  -- agrees almost everywhere there with the weak derivative of the representative (uniqueness).
  have hc := hf.continuous
  have hx (a : M) := IsManifold.chart_mem_maximalAtlas (I := I) (n := 1) (M := M) a
  have hy (b : N) := IsManifold.chart_mem_maximalAtlas (I := J) (n := 1) (M := N) b
  have hW (a : M) := ((memW1pLoc_iff (μ := volume)).1
    (hf.memW1pLoc_extend_comp_extend_symm (hx a) (hy (f a)))).2
  choose g hg _ using hW
  -- A countable family of pairs of preferred charts covering `M`, and a choice of one at each
  -- point.
  obtain ⟨s, hs, hcover⟩ := TopologicalSpace.countable_cover_nhds fun a : M ↦
    ((chartAt H a).open_source.inter ((chartAt H' (f a)).open_source.preimage hc)).mem_nhds
      ⟨mem_chart_source H a, mem_chart_source H' (f a)⟩
  have hcz (z : M) : ∃ c ∈ s, z ∈ (chartAt H c).source ∩ f ⁻¹' (chartAt H' (f c)).source := by
    obtain ⟨c, hc, hz⟩ := mem_iUnion₂.1 (hcover.ge (mem_univ z))
    exact ⟨c, hc, hz⟩
  choose c hcs hzc using hcz
  -- The weak derivative of the representative at `a`, read back on `M`.
  let D (a : M) (x : M) : TangentSpace I x →L[ℝ] TangentSpace J (f x) :=
    mfderivWithin 𝓘(ℝ, E') J ((chartAt H' (f a)).extend J).symm (range J)
      ((chartAt H' (f a)).extend J (f x)) ∘L g a ((chartAt H a).extend I x) ∘L
        mvfderiv I ((chartAt H a).extend I) x
  refine ⟨fun x ↦ D (c x) x, fun x ↦ (hasWeakFDerivOn_chartDomain_iff x).2 ?_⟩
  -- Over the domain of each pair `a`, the reading of `g a` is a weak derivative in the charts at
  -- `x` and `f x`.
  have hD (a : M) := hasWeakFDerivOn_chartTangentHom_readBack hc (hx a) (hx x) (hy (f a))
    (hy (f x)) (hg a)
  have hae : ∀ᵐ y ∂volume, ∀ a ∈ s, y ∈ ((chartAt H x).extend I).target ∩
      ((chartAt H x).extend I).symm ⁻¹' ((chartAt H a).source ∩
        f ⁻¹' ((chartAt H' (f a)).source ∩ (chartAt H' (f x)).source)) →
      chartTangentHom I J (chartAt H x) (chartAt H' (f x)) f (D a) y = g x y := by
    have hΩ (a : M) := (chartAt H x).isOpen_extend_target_inter_preimage (I := I)
      ((chartAt H a).open_source.inter
        (((chartAt H' (f a)).open_source.inter (chartAt H' (f x)).open_source).preimage hc))
    refine (ae_ball_iff hs).2 fun a _ ↦ (ae_restrict_iff' (hΩ a).measurableSet).1 ?_
    exact (hD a).ae_eq ((hg x).mono (Ω' := ⟨_, hΩ a⟩)
      (interior_maximal (fun y hy ↦ ⟨hy.1, hy.2.2.2⟩) (hΩ a)))
  refine (hg x).congr_ae_deriv ((ae_restrict_iff' isOpen_interior.measurableSet).2 ?_)
  filter_upwards [hae] with y hy hyΩ
  have hyΩ' := interior_subset hyΩ
  set z := ((chartAt H x).extend I).symm y
  exact (hy (c z) (hcs z) ⟨hyΩ'.1, (hzc z).1, (hzc z).2, hyΩ'.2⟩).symm.trans
    (chartTangentHom_congr rfl)

/-- On a second-countable manifold, `f` is in `W^{1,p}_loc(M, N)` exactly when it is continuous and
has a weak differential whose chart expressions in the preferred charts are locally `Lᵖ`. -/
theorem isSobolevMap_iff_exists_hasWeakMFDerivMap [SecondCountableTopology M] :
    IsSobolevMap I J p f ↔ Continuous f ∧
      ∃ Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x), HasWeakMFDerivMap I J f Df ∧
        ∀ x : M, MemLpLoc p (chartDomain I J f x)
          (chartTangentHom I J (chartAt H x) (chartAt H' (f x)) f Df) volume := by
  refine ⟨fun hf ↦ ?_, fun ⟨hc, Df, hDf, hLp⟩ ↦ isSobolevMap_iff.2 ⟨hc, fun x ↦
    (memW1pLoc_iff (μ := volume)).2 ⟨?_, _, hDf x, hLp x⟩⟩⟩
  · obtain ⟨Df, hDf⟩ := hf.exists_hasWeakMFDerivMap
    refine ⟨hf.continuous, Df, hDf, fun x ↦ ?_⟩
    rw [coe_chartDomain, extChartAt_source]
    exact hf.memLpLoc_chartTangentHom hDf (IsManifold.chart_mem_maximalAtlas x)
      (IsManifold.chart_mem_maximalAtlas (f x))
  -- A continuous representative is locally `Lᵖ`.
  refine ContinuousOn.memLpLoc ((hc.continuousOn.extend_comp_extend_symm (s := univ)
    (chartAt H x) (chartAt H' (f x))).mono fun y hy ↦ ?_)
  have hy' := chartDomain_subset hy
  exact ⟨hy'.1, mem_univ _, by rw [← extChartAt_source (I := J)]; exact hy'.2⟩

end Atlas

/-! ### Maps from a Riemann surface -/

section RiemannSurface

open scoped ContDiff

variable [J.Boundaryless] [CompleteSpace E'] [IsManifold J ∞ N] {X : Type*} [TopologicalSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] {u : X → N}
  {du : (x : X) → TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace J (u x)}

/-- On a Riemann surface `X` without boundary, `du` is a weak differential of `u : X → N` in the
sense of `TauCeti.HasWeakMFDeriv`, tested on the holomorphic maximal atlas of `X`, exactly when `u`
is continuous and `du` is a weak differential of `u` in the sense of `HasWeakMFDerivMap`, for `X`
seen as a real manifold. -/
theorem hasWeakMFDeriv_iff_hasWeakMFDerivMap :
    HasWeakMFDeriv J u du ↔ Continuous u ∧ HasWeakMFDerivMap 𝓘(ℝ, ℂ) J u du := by
  have : IsManifold 𝓘(ℝ, ℂ) 1 X := IsManifold.restrictScalars_of_ne_zero 1 one_ne_zero ‹_›
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  rw [hasWeakMFDeriv_iff_chartAt]
  refine and_congr_right fun hc ↦ ?_
  rw [hasWeakMFDerivMap_iff_of_iUnion_source_eq_univ hc IsManifold.chart_mem_maximalAtlas
    (iUnion_source_chartAt ℂ X) IsManifold.chart_mem_maximalAtlas (iUnion_source_chartAt H' N)]
  simp only [extChartAt, OpenPartialHomeomorph.extend_modelWithCornersSelf,
    OpenPartialHomeomorph.coe_toPartialEquiv_symm]
  -- The two sides differ only in writing the open set as `Opens.interior s` or as
  -- `⟨interior s, isOpen_interior⟩`, which agree by the definition of `Opens.interior`.
  rfl

end RiemannSurface

end TauCeti
