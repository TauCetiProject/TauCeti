/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure.AEMeasurableMap.Density
public import TauCeti.Geometry.Manifold.Sobolev.Map.WeakDifferential
public import TauCeti.Topology.VectorBundle.Riemannian.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Topology.VectorBundle.OperatorNorm

/-!
# Operator norm of the weak differential

For a continuous map between manifolds with continuous Riemannian metrics, the operator norm of
a weak differential is almost everywhere strongly measurable for any positive continuous
density measure. It is independent of the representative of the weak differential up to a null
set. For a continuously differentiable map the norm of the classical differential is continuous.

The norm considered here is the operator norm between the tangent spaces with their fibre metrics,
as used for quasiregular maps by S. Heikkilä and P. Pankka, *De Rham algebras of closed
quasiregularly elliptic manifolds are Euclidean*, Ann. of Math. 201 (2025), §1.
-/

public section

open Bundle MeasureTheory Set TopologicalSpace
open scoped Manifold Topology

namespace TauCeti

variable {E H M F K N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [TopologicalSpace N] [ChartedSpace K N]
  [IsManifold J 1 N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]
  {f : M → N} {Df Df' : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)}

section Measurability

variable [MeasureSpace E] [BorelSpace E] [I.Boundaryless]

/-- On the overlap of a source and target chart, the norm of a chart-measurable differential
is almost everywhere strongly measurable. Here the norm is taken in the tangent metrics
and the measure is read in the source chart. -/
theorem IsChartMeasurableMFDeriv.aestronglyMeasurable_norm_comp_extChartAt_symm
    (hDf : IsChartMeasurableMFDeriv I J f Df) (hf : Continuous f) (x₀ : M) (y₀ : N) :
    AEStronglyMeasurable (fun z ↦ ‖Df ((extChartAt I x₀).symm z)‖)
      (volume.restrict (chartPreimageDomain I J x₀ y₀ f)) := by
  let U := chartPreimageDomain I J x₀ y₀ f
  let x (z : U) := (extChartAt I x₀).symm z
  let e := trivializationAt E (TangentSpace I) x₀
  let e' := trivializationAt F (TangentSpace J) y₀
  have hU := (isOpen_chartPreimageDomain (I := I) (J := J) hf x₀ y₀).measurableSet
  have hx (z : U) : x z ∈ e.baseSet := by
    rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)]
    exact (extChartAt I x₀).map_target ((mem_chartPreimageDomain.1 z.property).1)
  have hy (z : U) : f (x z) ∈ e'.baseSet := by
    rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := J)]
    exact (mem_chartPreimageDomain.1 z.property).2
  have hxc : Continuous x :=
    ((continuousOn_extChartAt_symm x₀).mono fun _ hz ↦ (mem_chartPreimageDomain.1 hz).1).domRestrict
  let coeff := chartTangentHom I J (chartAt H x₀) (chartAt K y₀) f Df
  let μ := Measure.comap (Subtype.val : U → E) volume
  have hmap : Measure.map (Subtype.val : U → E) μ = volume.restrict U :=
    map_comap_subtypeVal hU volume
  have hsub := MeasurableEmbedding.subtypeVal hU
  have hcoeff : AEStronglyMeasurable (coeff ∘ (Subtype.val : U → E)) μ := by
    apply hsub.aestronglyMeasurable_map_iff.1
    rw [hmap]
    exact isChartMeasurableMFDeriv_iff.1 hDf x₀ y₀
  let g (p : U × (E →L[ℝ] F)) : e.baseSet × e'.baseSet × (E →L[ℝ] F) :=
    (⟨x p.1, hx p.1⟩, ⟨f (x p.1), hy p.1⟩, p.2)
  have hg : Continuous g :=
    ((hxc.comp continuous_fst).subtype_mk _).prodMk
      (((hf.comp (hxc.comp continuous_fst)).subtype_mk _).prodMk continuous_snd)
  have hn := ((e.continuous_norm_symmL_comp e' (continuous_norm_bundle _ _)
    (continuous_norm_bundle _ _)).comp hg).comp_aestronglyMeasurable
      (continuous_id.aestronglyMeasurable.prodMk hcoeff)
  rw [← hmap]
  refine hsub.aestronglyMeasurable_map_iff.2 (hn.congr (Filter.Eventually.of_forall fun z ↦ ?_))
  have hc : coeff z = ContinuousLinearMap.inCoordinates E (TangentSpace I) F (TangentSpace J)
      x₀ (x z) y₀ (f (x z)) (Df (x z)) := by
    have hz : extChartAt I x₀ (x z) = (z : E) :=
      (extChartAt I x₀).right_inv ((mem_chartPreimageDomain.1 z.property).1)
    have hchart := chartTangentHom_chartAt_eq_inCoordinates Df
      (by simpa only [e, TangentBundle.trivializationAt_baseSet] using hx z)
      (by simpa only [e', TangentBundle.trivializationAt_baseSet] using hy z)
    rw [hz] at hchart
    exact hchart
  dsimp only [g, Function.comp_apply, id_eq]
  rw [hc, ContinuousLinearMap.symmL_comp_inCoordinates
    (V := TangentSpace I) (W := TangentSpace J) (hx z) (hy z) (Df (x z))]

/-- A chart-measurable differential along a continuous map has chart-measurable operator norm.
The target need not have a countable atlas. -/
theorem IsChartMeasurableMFDeriv.isChartAEMeasurableMap_norm
    (hDf : IsChartMeasurableMFDeriv I J f Df) (hf : Continuous f) :
    IsChartAEMeasurableMap I (fun x ↦ ‖Df x‖) := by
  refine isChartAEMeasurableMap_iff.2 fun x₀ ↦ ?_
  have hu : (⋃ y₀, chartPreimageDomain I J x₀ y₀ f) = (extChartAt I x₀).target := by
    ext z
    simp only [mem_iUnion, mem_chartPreimageDomain]
    exact ⟨fun ⟨_, hz, _⟩ ↦ hz, fun hz ↦
      ⟨f ((extChartAt I x₀).symm z), hz, mem_extChartAt_source _⟩⟩
  obtain ⟨s, hs, hcover⟩ := isOpen_iUnion_countable _
    (fun y₀ ↦ isOpen_chartPreimageDomain (I := I) (J := J) hf x₀ y₀)
  have : Countable s := hs.to_subtype
  rw [← hu, ← hcover, biUnion_eq_iUnion, aemeasurable_iUnion_iff]
  exact fun y₀ ↦ (hDf.aestronglyMeasurable_norm_comp_extChartAt_symm hf x₀ y₀).aemeasurable

/-- The operator norm of a weak differential of a continuous map is almost everywhere strongly
measurable for any positive continuous density measure. -/
theorem HasWeakMFDerivMap.aestronglyMeasurable_norm [(volume : Measure E).IsAddHaarMeasure]
    [J.Boundaryless] [CompleteSpace F]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] {μ : Measure M}
    (hDf : HasWeakMFDerivMap I J f Df) (hf : Continuous f) (hμ : IsPositiveDensityMeasure I μ) :
    AEStronglyMeasurable (fun x ↦ ‖Df x‖) μ :=
  hμ.isChartAEMeasurableMap_iff_aestronglyMeasurable.1
    ((hDf.isChartMeasurableMFDeriv hf).isChartAEMeasurableMap_norm hf)

end Measurability

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)] in
/-- Two weak differentials of the same continuous map have equal operator norms almost
everywhere for a positive continuous density measure. -/
theorem HasWeakMFDerivMap.ae_eq_norm [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    {μ : Measure M} (hDf : HasWeakMFDerivMap I J f Df) (hDf' : HasWeakMFDerivMap I J f Df')
    (hf : Continuous f) (hμ : IsPositiveDensityMeasure I μ) :
    (fun x ↦ ‖Df x‖) =ᵐ[μ] (fun x ↦ ‖Df' x‖) := by
  rw [Filter.EventuallyEq, hμ.ae_eq]
  exact (hDf.ae_eq hf hDf').mono fun _ h ↦ congrArg norm h

/-- The Riemannian operator norm of the classical differential of a continuously differentiable
map is continuous. -/
theorem _root_.ContMDiff.continuous_norm_mfderiv (hf : ContMDiff I J 1 f) :
    Continuous (fun x ↦ ‖mfderiv I J f x‖) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let e := trivializationAt E (TangentSpace I) x₀
  let e' := trivializationAt F (TangentSpace J) (f x₀)
  let U := e.baseSet ∩ f ⁻¹' e'.baseSet
  have hU : IsOpen U := e.open_baseSet.inter (e'.open_baseSet.preimage hf.continuous)
  have hx₀ : x₀ ∈ U :=
    ⟨FiberBundle.mem_baseSet_trivializationAt' _, FiberBundle.mem_baseSet_trivializationAt' _⟩
  let A (x : M) := ContinuousLinearMap.inCoordinates E (TangentSpace I) F (TangentSpace J)
    x₀ x (f x₀) (f x) (mfderiv I J f x)
  have hA : ContinuousAt A x₀ := ((hf x₀).mfderiv_const (m := 0) (by simp)).continuousAt
  let g (x : U) : e.baseSet × e'.baseSet × (E →L[ℝ] F) :=
    (⟨x, x.property.1⟩, ⟨f x, x.property.2⟩, A x)
  have hAs : ContinuousAt (A ∘ (Subtype.val : U → M)) ⟨x₀, hx₀⟩ :=
    hA.comp continuousAt_subtypeVal
  have hg : ContinuousAt g ⟨x₀, hx₀⟩ :=
    (continuousAt_subtypeVal.codRestrict _).prodMk
      (((hf.continuous.comp continuous_subtypeVal).continuousAt.codRestrict _).prodMk
        hAs)
  have hn := (e.continuous_norm_symmL_comp e' (continuous_norm_bundle _ _)
    (continuous_norm_bundle _ _)).continuousAt.comp hg
  have heq (x : U) : ‖e'.symmL ℝ (f x) ∘L A x ∘L e.continuousLinearMapAt ℝ x‖ =
      ‖mfderiv I J f x‖ := by
    dsimp only [A]
    rw [ContinuousLinearMap.symmL_comp_inCoordinates x.property.1 x.property.2]
  have hnorm : ContinuousAt (fun x : U ↦ ‖mfderiv I J f x‖) ⟨x₀, hx₀⟩ :=
    hn.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ (heq x).symm)
  exact ((continuousWithinAt_iff_continuousAt_domRestrict
    (fun x ↦ ‖mfderiv I J f x‖) hx₀).2 hnorm).continuousAt (hU.mem_nhds hx₀)

end TauCeti
