/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Seminorm.OpNorm
public import TauCeti.Geometry.Manifold.Measure.AEMeasurableMap
public import TauCeti.Geometry.Manifold.Measure.MemLpLoc
public import TauCeti.Geometry.Manifold.Measure.PositiveDensity
public import TauCeti.Geometry.Manifold.Sobolev.Map.WeakDifferential
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Norm
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.Measure.AEMeasurableMap.Density
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.MeasureTheory.Function.StronglyMeasurable.ContinuousOn

/-!
# The norm of the differential of a Sobolev map between manifolds

Let `M` and `N` carry families of norms `ν x` on `T_xM` and `ν' y` on `T_yN`, and let
`Df x : T_xM →L[ℝ] T_{f x}N` be a family of linear maps along `f : M → N`, such as a weak
differential of a Sobolev map. The function `TauCeti.mfderivNorm ν ν' f Df`, written `‖Df‖` below,
is `x ↦ ‖Df x‖`, the operator norm for `ν x` and `ν' (f x)` (`Seminorm.opNorm`). For Riemannian
metrics it is the operator norm of `Df x` (`TauCeti.mfderivNorm_normSeminorm`). The norms are
required to be compatible continuous tangent norms (`TauCeti.IsContinuousTangentNorm`); they need
not come from an inner product, and `N` may be modelled on a Banach space.

## Main results

* `TauCeti.IsChartMeasurableMFDeriv.isChartAEMeasurableMap_mfderivNorm` and
  `TauCeti.IsChartMeasurableMFDeriv.aestronglyMeasurable_mfderivNorm`: for continuous `f` and a
  chart measurable family `Df`, in particular for a weak differential, `‖Df‖` is chart
  almost-everywhere measurable, and almost everywhere strongly measurable for every positive
  continuous density measure.
* `TauCeti.HasWeakMFDerivMap.mfderivNorm_ae_eq`: `‖Df‖` does not depend on the choice of the weak
  differential, almost everywhere.
* `ContMDiff.continuous_mfderivNorm`: for `C¹` maps, `x ↦ ‖mfderiv f x‖` is continuous.
* `TauCeti.isSobolevMap_iff_memLpLocM_mfderivNorm`: **the `Lᵖ` characterization.** A continuous map
  with a weak differential `Df` is in `W^{1,p}_loc(M, N)` exactly when `‖Df‖` is locally `Lᵖ`. In
  particular the condition on `‖Df‖` does not depend on the tangent norms.
  The hypothesis says that `f` is in `W^{1,1}_loc(M, N)`, a weak differential being locally
  integrable in charts. `TauCeti.isSobolevMap_iff_exists_memLpLocM_mfderivNorm` is the version in
  which the weak differential is part of the condition.

## Implementation notes

In charts at `x₀` and `y₀`, `‖Df‖` is the operator norm of the chart expression of `Df` for the
norms `ν` and `ν'` read in the tangent trivializations at `x₀` and `y₀`. That operator norm depends
continuously on the point and on the linear map jointly (`Seminorm.tendsto_opNorm`), which gives
measurability although neither `Df` nor its coefficients are continuous; and near a point it is
comparable with the norm of the chart expression.

## References

* S. Heikkilä and P. Pankka, *De Rham algebras of closed quasiregularly elliptic manifolds
  are Euclidean*, §1.
* A. Convent, J. Van Schaftingen, *Intrinsic colocal weak derivatives and Sobolev spaces between
  manifolds*, Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) 16 (2016), §1.1 and Definition 2.1.
-/

public section

open Bundle Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Manifold Topology

namespace TauCeti

variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] {f : M → N}
  {Df Df' : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)}
  {ν : ∀ x : M, Seminorm ℝ (TangentSpace I x)} {ν' : ∀ y : N, Seminorm ℝ (TangentSpace J y)}

/-- The norm of a family `Df x : T_xM →L[ℝ] T_{f x}N` along `f`, for families of norms `ν` on the
tangent spaces of `M` and `ν'` on those of `N`: at `x`, the operator norm of `Df x` for the norms
`ν x` and `ν' (f x)`. -/
noncomputable def mfderivNorm (ν : ∀ x : M, Seminorm ℝ (TangentSpace I x))
    (ν' : ∀ y : N, Seminorm ℝ (TangentSpace J y)) (f : M → N)
    (Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)) (x : M) : ℝ :=
  (ν x).opNorm (ν' (f x)) (Df x).toLinearMap

/-- Unfolding `TauCeti.mfderivNorm` at a point. -/
theorem mfderivNorm_apply (x : M) :
    mfderivNorm ν ν' f Df x = (ν x).opNorm (ν' (f x)) (Df x).toLinearMap := by rfl

/-- The norm of a family along `f` is nonnegative. -/
theorem mfderivNorm_nonneg (x : M) : 0 ≤ mfderivNorm ν ν' f Df x := Seminorm.opNorm_nonneg

/-- For norms given by instances on the tangent spaces, in particular for Riemannian metrics, the
norm of a family along `f` is the pointwise operator norm. -/
@[simp]
theorem mfderivNorm_normSeminorm
    [RiemannianBundle fun x : M ↦ TangentSpace I x] [RiemannianBundle fun y : N ↦ TangentSpace J y]
    (f : M → N) (Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)) (x : M) :
    mfderivNorm (fun x ↦ normSeminorm ℝ (TangentSpace I x))
      (fun y ↦ normSeminorm ℝ (TangentSpace J y)) f Df x = ‖Df x‖ :=
  Seminorm.opNorm_normSeminorm (Df x)

/-- For a map between normed spaces seen as manifolds over themselves, with their own norms on the
tangent spaces, the norm of a family along `f` is the pointwise operator norm. -/
theorem mfderivNorm_modelSpace (f : E → E')
    (Df : (x : E) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E') (f x)) (x : E) :
    mfderivNorm (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E')) (fun _ ↦ normSeminorm ℝ E)
      (fun _ ↦ normSeminorm ℝ E') f Df x = ‖(show E →L[ℝ] E' from Df x)‖ :=
  Seminorm.opNorm_normSeminorm (V := E) (W := E') (Df x)

/-- If `Df x` preserves the norms of tangent vectors, as does the differential of a local isometry,
then `‖Df x‖ = 1`, provided `ν x` is not zero. -/
theorem mfderivNorm_eq_one {x : M} (h : ∀ v, ν' (f x) (Df x v) = ν x v) (hν : ∃ v, ν x v ≠ 0) :
    mfderivNorm ν ν' f Df x = 1 :=
  Seminorm.opNorm_eq_of_forall_apply_eq (fun v ↦ by simpa using h v) hν

section Chart

variable [IsManifold I 1 M] [IsManifold J 1 N]

/-- The tangent norm `ν x`, read in the tangent trivialization at `x₀`. -/
private noncomputable def chartNorm (ν : ∀ x : M, Seminorm ℝ (TangentSpace I x)) (x₀ x : M) :
    Seminorm ℝ E :=
  (ν x).comp ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x).toLinearMap

private theorem chartNorm_apply (x₀ x : M) (v : E) :
    chartNorm ν x₀ x v = ν x ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x v) := rfl

/-- The norm of `Df x` is the operator norm of its expression in tangent trivializations, for the
norms read in these trivializations. -/
private theorem mfderivNorm_eq_inCoordinates {x₀ x : M} {y₀ : N}
    (hx : x ∈ (chartAt H x₀).source) (hy : f x ∈ (chartAt H' y₀).source) :
    mfderivNorm ν ν' f Df x = (chartNorm ν x₀ x).opNorm (chartNorm ν' y₀ (f x))
      (ContinuousLinearMap.inCoordinates E (TangentSpace I) E' (TangentSpace J)
        x₀ x y₀ (f x) (Df x)).toLinearMap := by
  have hx' : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by simpa using hx
  have hy' : f x ∈ (trivializationAt E' (TangentSpace J) y₀).baseSet := by simpa using hy
  refine (Seminorm.opNorm_comp (fun v ↦ ⟨_, Trivialization.symmL_continuousLinearMapAt
    (R := ℝ) _ hx' v⟩) fun v ↦ ?_).symm
  exact Trivialization.symmL_continuousLinearMapAt (R := ℝ) _ hy' _

/-- The norm of `Df`, read in a source chart, is the operator norm of the chart expression of
`Df`. -/
private theorem mfderivNorm_extChartAt_symm {x₀ : M} {y₀ : N} {y : E}
    (hy : y ∈ chartPreimageDomain I J x₀ y₀ f) :
    mfderivNorm ν ν' f Df ((extChartAt I x₀).symm y) =
      (chartNorm ν x₀ ((extChartAt I x₀).symm y)).opNorm
        (chartNorm ν' y₀ (f ((extChartAt I x₀).symm y)))
        (chartTangentHom I J (chartAt H x₀) (chartAt H' y₀) f Df y).toLinearMap := by
  rw [mem_chartPreimageDomain, extChartAt_source] at hy
  have hx : (extChartAt I x₀).symm y ∈ (chartAt H x₀).source := by
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I x₀).map_target hy.1
  rw [mfderivNorm_eq_inCoordinates hx hy.2, ← chartTangentHom_chartAt_eq_inCoordinates Df hx hy.2,
    (extChartAt I x₀).right_inv hy.1]

variable (hν : IsContinuousTangentNorm I M ν) (hν' : IsContinuousTangentNorm J N ν')
include hν hν'

/-- Joint continuity: if the points `g a` converge to `x₁`, their images `f (g a)` to `f x₁`, and
the linear maps `T a` to `T₀`, then the operator norms for the norms read in the trivializations at
`x₀` and `y₀` converge. -/
private theorem tendsto_opNorm_chartNorm {α : Type*} {l : Filter α} {x₀ x₁ : M} {y₀ : N}
    (hx : x₁ ∈ (chartAt H x₀).source) (hy : f x₁ ∈ (chartAt H' y₀).source) {g : α → M}
    (hg : Tendsto g l (𝓝 x₁)) (hfg : Tendsto (fun a ↦ f (g a)) l (𝓝 (f x₁)))
    {T : α → E →L[ℝ] E'} {T₀ : E →L[ℝ] E'} (hT : Tendsto T l (𝓝 T₀)) :
    Tendsto (fun a ↦ (chartNorm ν x₀ (g a)).opNorm (chartNorm ν' y₀ (f (g a))) (T a).toLinearMap) l
      (𝓝 ((chartNorm ν x₀ x₁).opNorm (chartNorm ν' y₀ (f x₁)) T₀.toLinearMap)) := by
  have hx' : x₁ ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by simpa using hx
  have hy' : f x₁ ∈ (trivializationAt E' (TangentSpace J) y₀).baseSet := by simpa using hy
  obtain ⟨c, hc, C, h⟩ := hν.exists_bounds_of_mem _ hx'
  obtain ⟨_, _, C', h'⟩ := hν'.exists_bounds_of_mem _ hy'
  exact Seminorm.tendsto_opNorm hc (fun v ↦ (h v).1) (fun v ↦ (h' v).2)
    (fun ε hε ↦ hg.eventually (hν.eventually_abs_sub_le_of_mem _ hx' hε))
    (fun ε hε ↦ hfg.eventually (hν'.eventually_abs_sub_le_of_mem _ hy' hε)) hT

/-- Near a point where `f` is continuous, the norm of `Df` read in a source chart is comparable
with the norm of the chart expression of `Df`, with constants independent of `Df`. -/
private theorem exists_bounds_mfderivNorm {x₀ x₁ : M} {y₀ : N} (hf : ContinuousAt f x₁)
    (hx : x₁ ∈ (chartAt H x₀).source) (hy : f x₁ ∈ (chartAt H' y₀).source) :
    ∃ c > 0, ∃ C, ∀ᶠ x in 𝓝 x₁, ∀ Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x),
      ∀ y ∈ chartPreimageDomain I J x₀ y₀ f, (extChartAt I x₀).symm y = x →
        c * ‖chartTangentHom I J (chartAt H x₀) (chartAt H' y₀) f Df y‖ ≤
            mfderivNorm ν ν' f Df x ∧
          mfderivNorm ν ν' f Df x ≤
            C * ‖chartTangentHom I J (chartAt H x₀) (chartAt H' y₀) f Df y‖ := by
  obtain ⟨c, hc, C, h⟩ := hν.eventually_bounds (trivializationAt E (TangentSpace I) x₀)
    (b₀ := x₁) (by simpa using hx)
  obtain ⟨c', hc', C', h'⟩ := hν'.eventually_bounds (trivializationAt E' (TangentSpace J) y₀)
    (b₀ := f x₁) (by simpa using hy)
  refine ⟨c' / (max C 0 + 1), by positivity, max C' 0 / c, ?_⟩
  filter_upwards [h, hf.eventually h'] with x hN hN' Df y hy hyx
  subst hyx
  rw [mfderivNorm_extChartAt_symm hy]
  have hC (v : E) : C * ‖v‖ ≤ (max C 0 + 1) * ‖v‖ := by
    gcongr; exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hC' (w : E') : C' * ‖w‖ ≤ max C' 0 * ‖w‖ := by gcongr; exact le_max_left _ _
  exact ⟨Seminorm.mul_norm_le_opNorm hc (by positivity)
      (fun v ↦ ⟨(hN v).1, (hN v).2.trans (hC v)⟩) hc' (le_max_right _ _)
      fun w ↦ ⟨(hN' w).1, (hN' w).2.trans (hC' w)⟩,
    Seminorm.opNorm_le_mul_norm hc (le_max_right _ _) (fun v ↦ (hN v).1)
      fun w ↦ (hN' w).2.trans (hC' w)⟩

/-- In a source chart, around each point that `f` maps into the chart source at `y₀`, the norm of
`Df` is comparable with the norm of the chart expression of `Df`. -/
private theorem exists_isOpen_bounds_mfderivNorm [I.Boundaryless] (hf : Continuous f) {x₀ : M}
    {y₀ : N} {y : E} (hy : y ∈ chartPreimageDomain I J x₀ y₀ f) :
    ∃ V ⊆ chartPreimageDomain I J x₀ y₀ f, IsOpen V ∧ y ∈ V ∧ ∃ c > 0, ∃ C, ∀ z ∈ V,
      c * ‖chartTangentHom I J (chartAt H x₀) (chartAt H' y₀) f Df z‖ ≤
          mfderivNorm ν ν' f Df ((extChartAt I x₀).symm z) ∧
        mfderivNorm ν ν' f Df ((extChartAt I x₀).symm z) ≤
          C * ‖chartTangentHom I J (chartAt H x₀) (chartAt H' y₀) f Df z‖ := by
  have hy' := hy
  rw [mem_chartPreimageDomain, extChartAt_source] at hy'
  have hx : (extChartAt I x₀).symm y ∈ (chartAt H x₀).source := by
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I x₀).map_target hy'.1
  obtain ⟨c, hc, C, h⟩ := exists_bounds_mfderivNorm hν hν' hf.continuousAt hx hy'.2
  obtain ⟨V, hV, hVo, hyV⟩ := mem_nhds_iff.1 (inter_mem
    ((isOpen_chartPreimageDomain hf x₀ y₀).mem_nhds hy)
    ((continuousAt_extChartAt_symm'' hy'.1).eventually h))
  exact ⟨V, fun z hz ↦ (hV hz).1, hVo, hyV, c, hc, C, fun z hz ↦ (hV hz).2 Df z (hV hz).1 rfl⟩

/-- **Continuity for `C¹` maps.** For a `C¹` map `f`, possibly between manifolds with boundary,
the function `x ↦ ‖mfderiv f x‖` is continuous. -/
theorem _root_.ContMDiff.continuous_mfderivNorm (hf : ContMDiff I J 1 f) :
    Continuous (mfderivNorm ν ν' f fun x ↦ mfderiv I J f x) := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  have hT : ContinuousAt (inTangentCoordinates I J id f (mfderiv I J f) x₀) x₀ :=
    ((hf x₀).mfderiv_const (m := 0) (by simp)).continuousAt
  have key := tendsto_opNorm_chartNorm hν hν' (mem_chart_source H x₀) (mem_chart_source H' (f x₀))
    tendsto_id hf.continuous.continuousAt hT
  have hev : mfderivNorm ν ν' f (fun x ↦ mfderiv I J f x) =ᶠ[𝓝 x₀] fun x ↦
      (chartNorm ν x₀ x).opNorm (chartNorm ν' (f x₀) (f x))
        (inTangentCoordinates I J id f (mfderiv I J f) x₀ x).toLinearMap := by
    filter_upwards [(chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀),
      hf.continuous.continuousAt.preimage_mem_nhds
        ((chartAt H' (f x₀)).open_source.mem_nhds (mem_chart_source H' (f x₀)))] with x hx hy
    exact mfderivNorm_eq_inCoordinates hx hy
  rw [ContinuousAt, hev.eq_of_nhds]
  exact key.congr' hev.symm

end Chart

section Measure

variable [MeasureSpace E] [BorelSpace E] [IsManifold I 1 M] [IsManifold J 1 N]

/-- **Measurability.** For a continuous map `f` and a chart measurable family `Df` along `f`, the
function `‖Df‖` is chart almost-everywhere measurable. -/
theorem IsChartMeasurableMFDeriv.isChartAEMeasurableMap_mfderivNorm
    [SecondCountableTopology E] [I.Boundaryless]
    (hDf : IsChartMeasurableMFDeriv I J f Df) (hf : Continuous f)
    (hν : IsContinuousTangentNorm I M ν) (hν' : IsContinuousTangentNorm J N ν') :
    IsChartAEMeasurableMap I (mfderivNorm ν ν' f Df) := by
  refine isChartAEMeasurableMap_iff.2 fun x₀ ↦ AEStronglyMeasurable.aemeasurable ?_
  -- On the part of the chart target that `f` maps into the chart source at `y₀`, `‖Df‖` is a
  -- continuous function of the point and of the chart expression of `Df`.
  have hpart (y₀ : N) : AEStronglyMeasurable (mfderivNorm ν ν' f Df ∘ (extChartAt I x₀).symm)
      (volume.restrict (chartPreimageDomain I J x₀ y₀ f)) := by
    have hΩ := (isOpen_chartPreimageDomain (I := I) (J := J) hf x₀ y₀).measurableSet
    have hcont : ContinuousOn (fun q : E × (E →L[ℝ] E') ↦
        (chartNorm ν x₀ ((extChartAt I x₀).symm q.1)).opNorm
          (chartNorm ν' y₀ (f ((extChartAt I x₀).symm q.1))) q.2.toLinearMap)
        (chartPreimageDomain I J x₀ y₀ f ×ˢ univ) := by
      rintro ⟨y, T⟩ ⟨hy, -⟩
      have hy' := hy
      rw [mem_chartPreimageDomain, extChartAt_source] at hy'
      have hg : Tendsto (fun q : E × (E →L[ℝ] E') ↦ (extChartAt I x₀).symm q.1)
          (𝓝[chartPreimageDomain I J x₀ y₀ f ×ˢ univ] (y, T)) (𝓝 ((extChartAt I x₀).symm y)) :=
        ((continuousAt_extChartAt_symm'' hy'.1).comp
          (f := (Prod.fst : E × (E →L[ℝ] E') → E)) (x := (y, T)) continuousAt_fst).mono_left
          nhdsWithin_le_nhds
      refine tendsto_opNorm_chartNorm hν hν' ?_ hy'.2 hg ((hf.tendsto _).comp hg)
        (continuousAt_snd.mono_left nhdsWithin_le_nhds)
      rw [← extChartAt_source (I := I)]
      exact (extChartAt I x₀).map_target hy'.1
    refine (hcont.comp_aestronglyMeasurable
      (aestronglyMeasurable_id.prodMk (isChartMeasurableMFDeriv_iff.1 hDf x₀ y₀))
      (ae_restrict_of_forall_mem hΩ fun y hy ↦ ⟨hy, mem_univ _⟩)).congr
      (ae_restrict_of_forall_mem hΩ fun y hy ↦ ?_)
    exact (mfderivNorm_extChartAt_symm hy).symm
  -- Countably many such parts cover the chart target.
  obtain ⟨t, -, ht, hcover⟩ := countable_cover_nhdsWithin
    (f := fun y ↦ chartPreimageDomain I J x₀ (f ((extChartAt I x₀).symm y)) f)
    (s := (extChartAt I x₀).target) fun y hy ↦ mem_nhdsWithin_of_mem_nhds <|
      (isOpen_chartPreimageDomain hf x₀ _).mem_nhds
        (mem_chartPreimageDomain.2 ⟨hy, mem_extChartAt_source _⟩)
  have := ht.to_subtype
  rw [biUnion_eq_iUnion] at hcover
  exact (AEStronglyMeasurable.iUnion fun y : t ↦ hpart _).mono_set hcover

section Haar

variable [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure]

/-- The norm of a weak differential does not depend, almost everywhere, on the choice of the weak
differential. -/
theorem HasWeakMFDerivMap.mfderivNorm_ae_eq (h : HasWeakMFDerivMap I J f Df)
    (h' : HasWeakMFDerivMap I J f Df') (hf : Continuous f) :
    mfderivNorm ν ν' f Df =ᶠ[Manifold.ae I M] mfderivNorm ν ν' f Df' := by
  filter_upwards [h.ae_eq hf h'] with x hx
  rw [mfderivNorm_apply, mfderivNorm_apply, hx]

variable [I.Boundaryless]

/-- **Measurability for density measures.** For a continuous map `f` and a chart measurable family
`Df` along `f`, the function `‖Df‖` is almost everywhere strongly measurable for every positive
continuous density measure on a Lindelöf manifold. -/
theorem IsChartMeasurableMFDeriv.aestronglyMeasurable_mfderivNorm [LindelofSpace M]
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} (hμ : IsPositiveDensityMeasure I μ)
    (hDf : IsChartMeasurableMFDeriv I J f Df) (hf : Continuous f)
    (hν : IsContinuousTangentNorm I M ν) (hν' : IsContinuousTangentNorm J N ν') :
    AEStronglyMeasurable (mfderivNorm ν ν' f Df) μ :=
  hμ.isChartAEMeasurableMap_iff_aestronglyMeasurable.1
    (hDf.isChartAEMeasurableMap_mfderivNorm hf hν hν')

variable [J.Boundaryless] {p : ℝ≥0∞}

/-- **The `Lᵖ` characterization of Sobolev maps.** Let `Df` be a weak differential of the continuous
map `f`, so that `f` is in `W^{1,1}_loc(M, N)`. Then `f` is in `W^{1,p}_loc(M, N)` exactly when
`‖Df‖` is locally `Lᵖ` on `M`, for any compatible continuous tangent norms on `M` and `N`. -/
theorem isSobolevMap_iff_memLpLocM_mfderivNorm (hf : Continuous f)
    (hDf : HasWeakMFDerivMap I J f Df) (hν : IsContinuousTangentNorm I M ν)
    (hν' : IsContinuousTangentNorm J N ν') :
    IsSobolevMap I J p f ↔ MemLpLocM I p (mfderivNorm ν ν' f Df) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨a⟩⟩
  · exact iff_of_true (isSobolevMap_iff.2 ⟨hf, isEmptyElim⟩) (memLpLocM_iff.2 isEmptyElim)
  -- A weak derivative has a complete codomain.
  have := (hasWeakMFDerivMap_iff.1 hDf a).completeSpace
  have hmeas := hDf.isChartMeasurableMFDeriv hf
  have hloc := fun x₀ y₀ y ↦ exists_isOpen_bounds_mfderivNorm (Df := Df) (x₀ := x₀) (y₀ := y₀)
    (y := y) hν hν' hf
  refine ⟨fun hS ↦ memLpLocM_iff.2 fun x₀ ↦ memLpLoc_iff_locally.2 fun y hy ↦ ?_,
    fun hL ↦ isSobolevMap_iff.2 ⟨hf, fun x₀ ↦ (memW1pLoc_iff (μ := volume)).2
      ⟨?_, _, hasWeakMFDerivMap_iff.1 hDf x₀, ?_⟩⟩⟩
  · set y₀ := f ((extChartAt I x₀).symm y)
    obtain ⟨V, hVΩ, hVo, hyV, c, -, C, hb⟩ := hloc x₀ y₀ y
      (mem_chartPreimageDomain.2 ⟨hy, mem_extChartAt_source _⟩)
    refine ⟨V, mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hyV), ?_⟩
    have hT : MemLpLoc p V (chartTangentHom I J (chartAt H x₀) (chartAt H' y₀) f Df) :=
      (hS.memLpLoc_chartTangentHom hDf (IsManifold.chart_mem_maximalAtlas x₀)
        (IsManifold.chart_mem_maximalAtlas y₀)).mono_set <| interior_maximal (fun z hz ↦ by
          have h := mem_chartPreimageDomain.1 (hVΩ hz)
          rw [extChartAt_source] at h
          exact h) hVo
    have hN := (isChartAEMeasurableMap_iff.1
      (hmeas.isChartAEMeasurableMap_mfderivNorm hf hν hν') x₀).aestronglyMeasurable
    refine (hT.const_smul C).of_le
      (hN.mono_set fun z hz ↦ (mem_chartPreimageDomain.1 (hVΩ hz)).1)
      (ae_restrict_of_forall_mem hVo.measurableSet fun z hz ↦ ?_)
    rw [Function.comp_apply, Real.norm_of_nonneg (mfderivNorm_nonneg _), Pi.smul_apply, norm_smul]
    exact (hb z hz).2.trans (by gcongr; exact Real.le_norm_self C)
  · -- A continuous representative is locally `Lᵖ`.
    refine ContinuousOn.memLpLoc ((hf.continuousOn.extend_comp_extend_symm (s := univ)
      (chartAt H x₀) (chartAt H' (f x₀))).mono fun y hy ↦ ?_)
    have hy' := chartDomain_subset hy
    exact ⟨hy'.1, mem_univ _, by rw [← extChartAt_source (I := J)]; exact hy'.2⟩
  · refine memLpLoc_iff_locally.2 fun y hy ↦ ?_
    obtain ⟨V, hVΩ, hVo, hyV, c, hc, C, hb⟩ := hloc x₀ (f x₀) y
      (mem_chartPreimageDomain.2 (chartDomain_subset hy))
    refine ⟨V, mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hyV), ?_⟩
    refine (((memLpLocM_iff.1 hL x₀).mono_set fun z hz ↦
      (mem_chartPreimageDomain.1 (hVΩ hz)).1).const_smul c⁻¹).of_le
      ((isChartMeasurableMFDeriv_iff.1 hmeas x₀ (f x₀)).mono_set hVΩ)
      (ae_restrict_of_forall_mem hVo.measurableSet fun z hz ↦ ?_)
    rw [Pi.smul_apply, norm_smul, Function.comp_apply, Real.norm_of_nonneg (mfderivNorm_nonneg _),
      Real.norm_of_nonneg (by positivity), le_inv_mul_iff₀ hc]
    exact (hb z hz).1

/-- For a map in `W^{1,p}_loc(M, N)`, the norm of every weak differential is locally `Lᵖ`. -/
theorem IsSobolevMap.memLpLocM_mfderivNorm (hf : IsSobolevMap I J p f)
    (hDf : HasWeakMFDerivMap I J f Df) (hν : IsContinuousTangentNorm I M ν)
    (hν' : IsContinuousTangentNorm J N ν') : MemLpLocM I p (mfderivNorm ν ν' f Df) :=
  (isSobolevMap_iff_memLpLocM_mfderivNorm hf.continuous hDf hν hν').1 hf

/-- On a second-countable manifold, `f` is in `W^{1,p}_loc(M, N)` exactly when it is continuous and
has a weak differential whose norm is locally `Lᵖ`. -/
theorem isSobolevMap_iff_exists_memLpLocM_mfderivNorm [SecondCountableTopology M]
    (hν : IsContinuousTangentNorm I M ν) (hν' : IsContinuousTangentNorm J N ν') :
    IsSobolevMap I J p f ↔ Continuous f ∧
      ∃ Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x),
        HasWeakMFDerivMap I J f Df ∧ MemLpLocM I p (mfderivNorm ν ν' f Df) := by
  refine ⟨fun hf ↦ ⟨hf.continuous, ?_⟩, fun ⟨hf, _, h, hL⟩ ↦
    (isSobolevMap_iff_memLpLocM_mfderivNorm hf h hν hν').2 hL⟩
  rcases isEmpty_or_nonempty M with hM | ⟨⟨a⟩⟩
  · exact ⟨isEmptyElim, hasWeakMFDerivMap_iff.2 isEmptyElim, memLpLocM_iff.2 isEmptyElim⟩
  have := (hf.memW1pLoc a).completeSpace
  exact hf.exists_hasWeakMFDerivMap.imp fun _ h ↦ ⟨h, hf.memLpLocM_mfderivNorm h hν hν'⟩

end Haar

end Measure

end TauCeti
