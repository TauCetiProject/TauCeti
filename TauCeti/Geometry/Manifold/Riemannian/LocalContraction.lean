/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
public import TauCeti.Topology.Homotopy.Affine
import TauCeti.Geometry.Manifold.Riemannian.Restriction.Distance

/-!
# Bi-Lipschitz convex charts for Riemannian manifolds with corners

Small balls in the convex model range give Lipschitz coordinate charts and Lipschitz
contractions at boundary and corner points. The straight-segment path estimate lifts the
centre-to-point comparison in Mathlib's `Geometry.Manifold.Riemannian.Basic` to pairs of
points in the same small convex chart.
-/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold NNReal

namespace TauCeti.Manifold

section Extended

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [PseudoEMetricSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

set_option backward.isDefEq.respectTransparency false in
/-- On a small ball intersected with the model range, the inverse chart is Lipschitz for
the extended Riemannian distance. -/
theorem exists_lipschitzOnWith_extChartAt_symm_ball_inter_range (x : M) :
    ∃ r > 0, ∃ C : ℝ≥0,
      LipschitzOnWith C (extChartAt I x).symm (ball (extChartAt I x x) r ∩ range I) := by
  obtain ⟨C, -, hC⟩ := eventually_eNorm_mfderivWithin_symm_extChartAt_lt I x
  obtain ⟨r, hr, hR⟩ := Metric.mem_nhdsWithin_iff.1
    (inter_mem (extChartAt_target_mem_nhdsWithin x) hC)
  refine ⟨r, hr, C, fun y hy z hz ↦ ?_⟩
  let η := ContinuousAffineMap.lineMap (R := ℝ) y z
  let γ := (extChartAt I x).symm ∘ η
  have hη : MapsTo η (Icc 0 1) (ball (extChartAt I x x) r ∩ range I) := by
    rw [mapsTo_iff_image_subset]
    rw [ContinuousAffineMap.coe_lineMap_eq, ← segment_eq_image_lineMap]
    exact ((convex_ball _ _).inter I.convex_range).segment_subset hy hz
  have htarget := hη.mono_right (hR.trans inter_subset_left)
  have hsmooth : CMDiff[Icc 0 1] 1 η :=
    (contMDiff_iff_contDiff.mpr (ContinuousAffineMap.contDiff _)).contMDiffOn
  have hd : riemannianEDist I ((extChartAt I x).symm y) ((extChartAt I x).symm z) ≤
      pathELength I γ 0 1 := by
    apply riemannianEDist_le_pathELength _ _ _ zero_le_one
    · exact (contMDiffOn_extChartAt_symm x).comp hsmooth htarget
    · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]
    · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]
  rw [IsRiemannianManifold.out (I := I)]
  refine hd.trans ?_
  rw [← lintegral_fderiv_lineMap_eq_edist, pathELength_eq_lintegral_mfderivWithin_Icc,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine setLIntegral_mono' measurableSet_Icc (fun t ht ↦ ?_)
  have hdiff : mfderiv[Icc 0 1] γ t =
      (mfderiv[range I] (extChartAt I x).symm (η t)) ∘L (mfderiv[Icc 0 1] η t) := by
    apply mfderivWithin_comp
    · exact mdifferentiableWithinAt_extChartAt_symm (htarget ht)
    · exact hsmooth.mdifferentiableOn one_ne_zero t ht
    · exact hη.mono_right inter_subset_right
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one t ht
  have hdiff_apply : mfderiv[Icc 0 1] γ t 1 =
      (mfderiv[range I] (extChartAt I x).symm (η t)) (mfderiv[Icc 0 1] η t 1) :=
    congr($hdiff 1)
  rw [hdiff_apply]
  refine (ContinuousLinearMap.le_opENorm _ _).trans ?_
  gcongr
  · exact (hR (hη ht)).2.le
  · simp only [mfderivWithin_eq_fderivWithin]
    exact le_of_eq rfl

end Extended

section Metric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [PseudoMetricSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Every point admits a bi-Lipschitz extended chart onto a small centered ball intersected
with the model range. -/
theorem exists_bilipschitz_chart_ball_inter_range (x : M) :
    ∃ (U : Opens M) (hx : x ∈ U) (r : ℝ) (hr : 0 < r),
      ∃ e : U ≃ₜ (ball (extChartAt I x x) r ∩ range I : Set E),
        e ⟨x, hx⟩ = ⟨extChartAt I x x,
          mem_ball_self hr, extChartAt_target_subset_range x
            ((extChartAt I x).map_source (mem_extChartAt_source x))⟩ ∧
        (∃ C, LipschitzWith C e) ∧ (∃ D, LipschitzWith D e.symm) := by
  let c := extChartAt I x
  obtain ⟨R, hR, C, hC⟩ := exists_lipschitzOnWith_extChartAt (I := I) x
  obtain ⟨S, hS, D, hD⟩ := exists_lipschitzOnWith_extChartAt_symm_ball_inter_range (I := I) x
  have hxsource : x ∈ c.source := mem_extChartAt_source x
  have hpre : c.symm ⁻¹' ball x R ∈ 𝓝 (c x) := by
    apply (continuousAt_extChartAt_symm x).preimage_mem_nhds
    rw [c.left_inv hxsource]
    exact ball_mem_nhds _ hR
  have hV : c.target ∩ c.symm ⁻¹' ball x R ∈ 𝓝[range I] (c x) :=
    inter_mem (extChartAt_target_mem_nhdsWithin x) (mem_nhdsWithin_of_mem_nhds hpre)
  obtain ⟨s, hs, hsV⟩ := Metric.mem_nhdsWithin_iff.1 hV
  let r := min s S
  have hr : 0 < r := lt_min hs hS
  let V := ball (c x) r ∩ range I
  have hsmall : V ⊆ c.target ∩ c.symm ⁻¹' ball x R :=
    (inter_subset_inter_left _ (ball_subset_ball (min_le_left s S))).trans hsV
  let U : Opens M := ⟨c.source ∩ c ⁻¹' ball (c x) r,
    (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
      isOpen_ball⟩
  let f (y : U) : V := ⟨c y, y.property.2,
    extChartAt_target_subset_range x (c.map_source y.property.1)⟩
  let g (z : V) : U := by
    have hz := (hsmall z.property).1
    exact ⟨c.symm z, c.map_target hz, by simpa only [mem_preimage, c.right_inv hz]
      using z.property.1⟩
  have hR' (y : U) : (y : M) ∈ ball x R := by
    have h := (hsmall (f y).property).2
    simpa only [mem_preimage, f, c.left_inv y.property.1] using h
  have hf : LipschitzWith C f := LipschitzWith.of_dist_le_mul fun y z ↦
    hC.dist_le_mul _ (hR' y) _ (hR' z)
  have hVS : V ⊆ ball (c x) S ∩ range I :=
    inter_subset_inter_left _ (ball_subset_ball (min_le_right s S))
  have hg : LipschitzWith D g := fun y z ↦ hD (hVS y.property) (hVS z.property)
  let e : U ≃ₜ V :=
    { toFun := f, invFun := g
      left_inv := fun y ↦ Subtype.ext (c.left_inv y.property.1)
      right_inv := fun z ↦ Subtype.ext (c.right_inv (hsmall z.property).1)
      continuous_toFun := hf.continuous, continuous_invFun := hg.continuous }
  exact ⟨U, ⟨hxsource, mem_ball_self hr⟩, r, hr, e, rfl, ⟨C, hf⟩, ⟨D, hg⟩⟩

/-- On a boundaryless manifold the chart target is the whole centered ball. -/
theorem exists_bilipschitz_chart_ball [I.Boundaryless] (x : M) :
    ∃ (U : Opens M) (hx : x ∈ U) (r : ℝ) (hr : 0 < r),
      ∃ e : U ≃ₜ Metric.ball (extChartAt I x x) r,
        e ⟨x, hx⟩ = ⟨extChartAt I x x, Metric.mem_ball_self hr⟩ ∧
        (∃ C, LipschitzWith C e) ∧ (∃ D, LipschitzWith D e.symm) := by
  obtain ⟨U, hx, r, hr, e, he, ⟨C, hC⟩, ⟨D, hD⟩⟩ :=
    exists_bilipschitz_chart_ball_inter_range (I := I) x
  let V := Metric.ball (extChartAt I x x) r
  let eV : (V ∩ range I : Set E) ≃ₜ V :=
    Homeomorph.setCongr (by rw [I.range_eq_univ, inter_univ])
  have hV : Isometry eV := fun _ _ ↦ rfl
  have hVi : Isometry eV.symm := fun _ _ ↦ rfl
  refine ⟨U, hx, r, hr, e.trans eV, ?_, ⟨_, hV.lipschitzWith.comp hC⟩,
    ⟨_, hD.comp hVi.lipschitzWith⟩⟩
  rw [Homeomorph.trans_apply, he]
  exact Subtype.ext rfl

include I in
/-- Every point has an open neighborhood with a locally Lipschitz contraction to that point,
including boundary and corner points. -/
theorem exists_locallyLipschitz_contraction (x : M) :
    ∃ (U : Opens M) (hx : x ∈ U),
      ∃ h : (ContinuousMap.id U).Homotopy (ContinuousMap.const U ⟨x, hx⟩),
        LocallyLipschitz h ∧ ∀ t, h (t, ⟨x, hx⟩) = ⟨x, hx⟩ := by
  obtain ⟨U, hx, r, -, e, -, ⟨C, hC⟩, ⟨D, hD⟩⟩ :=
    exists_bilipschitz_chart_ball_inter_range (I := I) x
  let xU : U := ⟨x, hx⟩
  let V := ball (extChartAt I x x) r ∩ range I
  have hconvex : Convex ℝ V := (convex_ball _ _).inter I.convex_range
  let f : C(U, V) := ⟨e, e.continuous⟩
  let g : C(U, V) := ContinuousMap.const U (e xU)
  let a := ContinuousMap.Homotopy.affineOfConvex hconvex f g
  have ha : LocallyLipschitz a :=
    ContinuousMap.Homotopy.locallyLipschitz_affineOfConvex hconvex
      hC.locallyLipschitz (LipschitzWith.const _).locallyLipschitz
  let h : (ContinuousMap.id U).Homotopy (ContinuousMap.const U xU) :=
    { toFun := e.symm ∘ a
      continuous_toFun := e.symm.continuous.comp a.continuous
      map_zero_left := fun y ↦
        (congrArg e.symm (a.map_zero_left y)).trans (e.symm_apply_apply y)
      map_one_left := fun y ↦
        (congrArg e.symm (a.map_one_left y)).trans (e.symm_apply_apply xU) }
  refine ⟨U, hx, h, hD.locallyLipschitz.comp ha, fun t ↦ ?_⟩
  change e.symm (a (t, xU)) = xU
  rw [ContinuousMap.Homotopy.affineOfConvex_eq_of_eq _ _ (show f xU = g xU from rfl)]
  exact e.symm_apply_apply xU

end Metric

section ExtendedMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [PseudoEMetricSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

include I in
/-- The local contraction theorem holds for the extended Riemannian distance, with no
connectedness assumption on the ambient manifold. -/
theorem exists_locallyLipschitz_contraction_of_extendedRiemannian (x : M) :
    ∃ (U : Opens M) (hx : x ∈ U),
      ∃ h : (ContinuousMap.id U).Homotopy (ContinuousMap.const U ⟨x, hx⟩),
        LocallyLipschitz h ∧ ∀ t, h (t, ⟨x, hx⟩) = ⟨x, hx⟩ := by
  let C := eballTopOpens x
  let xC : C := ⟨x, mem_eballTopOpens.2 (by rw [edist_self]; exact ENNReal.zero_lt_top)⟩
  obtain ⟨V, hxV, h, hh, hfix⟩ :=
    exists_locallyLipschitz_contraction (I := I) xC
  let U : Opens M := ⟨Subtype.val '' (V : Set C),
    C.isOpen.isOpenMap_subtypeVal _ V.isOpen⟩
  have hxU : x ∈ U := ⟨xC, hxV, rfl⟩
  let f (y : V) : U := ⟨y.val.val, y.val, y.property, rfl⟩
  let g (y : U) : V := by
    have hC : (y : M) ∈ C := by
      obtain ⟨z, -, he⟩ := y.property
      exact he ▸ z.property
    refine ⟨⟨y.val, hC⟩, ?_⟩
    obtain ⟨z, hz, he⟩ := y.property
    exact (Subtype.ext he : z = ⟨y.val, hC⟩) ▸ hz
  have hf : Isometry f := fun _ _ ↦ rfl
  have hfg (y : U) : f (g y) = y := Subtype.ext rfl
  have hcenter : g ⟨x, hxU⟩ = ⟨xC, hxV⟩ := Subtype.ext (Subtype.ext rfl)
  let k (z : unitInterval × U) := (z.1, g z.2)
  have hk : Isometry k := fun _ _ ↦ rfl
  let H : (ContinuousMap.id U).Homotopy (ContinuousMap.const U ⟨x, hxU⟩) :=
    { toFun := f ∘ h ∘ k
      continuous_toFun := hf.continuous.comp (h.continuous.comp hk.continuous)
      map_zero_left := fun y ↦ (congrArg f (h.map_zero_left (g y))).trans (hfg y)
      map_one_left := fun y ↦ (congrArg f (h.map_one_left (g y))).trans (Subtype.ext rfl) }
  refine ⟨U, hxU, H,
    hf.lipschitzWith.locallyLipschitz.comp (hh.comp hk.lipschitzWith.locallyLipschitz), ?_⟩
  intro t
  change f (h (t, g ⟨x, hxU⟩)) = ⟨x, hxU⟩
  rw [hcenter, hfix]

end ExtendedMetric

end TauCeti.Manifold
