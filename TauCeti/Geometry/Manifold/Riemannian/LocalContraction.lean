/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
public import TauCeti.Topology.Homotopy.Affine
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Restriction.Distance

/-!
# Locally Lipschitz contractions in Riemannian charts

Shrink an extended chart to the inverse image of a Euclidean ball on which the forward and
inverse coordinate maps have Lipschitz bounds. The straight-line contraction in the ball then
gives a locally Lipschitz contraction in the original Riemannian distance.
-/

public section

open Bundle Manifold Set TopologicalSpace
open scoped ContDiff ENNReal Manifold NNReal

namespace TauCeti.Manifold

section Metric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ProperSpace E] [TopologicalSpace H] [PseudoMetricSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Every point of a boundaryless Riemannian manifold has an open neighborhood with a
bi-Lipschitz extended chart onto a ball centered at the image of the point. -/
theorem exists_bilipschitz_chart_ball (x : M) :
    ∃ (U : Opens M) (hx : x ∈ U) (r : ℝ) (hr : 0 < r),
      ∃ e : U ≃ₜ Metric.ball (extChartAt I x x) r,
        e ⟨x, hx⟩ = ⟨extChartAt I x x, Metric.mem_ball_self hr⟩ ∧
        (∃ C, LipschitzWith C e) ∧ (∃ D, LipschitzWith D e.symm) := by
  let c := extChartAt I x
  obtain ⟨R, hR, C, hC⟩ := exists_lipschitzOnWith_extChartAt (I := I) x
  have hxsource : x ∈ c.source := mem_extChartAt_source x
  have hW : IsOpen (c.target ∩ c.symm ⁻¹' Metric.ball x R) :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := I) x) Metric.isOpen_ball
  have hcW : c x ∈ c.target ∩ c.symm ⁻¹' Metric.ball x R := by
    refine ⟨c.map_source hxsource, ?_⟩
    change c.symm (c x) ∈ Metric.ball x R
    rw [c.left_inv hxsource]
    exact Metric.mem_ball_self hR
  obtain ⟨s, hs, hsW⟩ := Metric.mem_nhds_iff.1 (hW.mem_nhds hcW)
  have hr : 0 < s / 2 := by positivity
  have hK : Metric.closedBall (c x) (s / 2) ⊆ c.target ∩ c.symm ⁻¹' Metric.ball x R :=
    (Metric.closedBall_subset_ball (by linarith)).trans hsW
  obtain ⟨D, hD⟩ := IsRiemannianManifold.exists_lipschitzOnWith_extChartAt_symm_of_isCompact
    (I := I) x (isCompact_closedBall _ _) (hK.trans inter_subset_left)
  let U : Opens M := ⟨c.source ∩ c ⁻¹' Metric.ball (c x) (s / 2),
    (continuousOn_extChartAt x).isOpen_inter_preimage
      (isOpen_extChartAt_source (I := I) x) Metric.isOpen_ball⟩
  let V := Metric.ball (c x) (s / 2)
  let f (y : U) : V := ⟨c y, y.property.2⟩
  let g (z : V) : U := by
    have hz := (hK (Metric.ball_subset_closedBall z.property)).1
    exact ⟨c.symm z, c.map_target hz, by simpa only [mem_preimage, c.right_inv hz] using z.property⟩
  have hR' (y : U) : (y : M) ∈ Metric.ball x R := by
    have h := (hK (Metric.ball_subset_closedBall (f y).property)).2
    simpa only [mem_preimage, f, c.left_inv y.property.1] using h
  have hf : LipschitzWith C f := LipschitzWith.of_dist_le_mul fun y z ↦
    hC.dist_le_mul _ (hR' y) _ (hR' z)
  have hg : LipschitzWith D g := LipschitzWith.of_dist_le_mul fun y z ↦
    hD.dist_le_mul _ (Metric.ball_subset_closedBall y.property)
      _ (Metric.ball_subset_closedBall z.property)
  let e : U ≃ₜ V :=
    { toFun := f, invFun := g
      left_inv := fun y ↦ Subtype.ext (c.left_inv y.property.1)
      right_inv := fun z ↦
        Subtype.ext (c.right_inv (hK (Metric.ball_subset_closedBall z.property)).1)
      continuous_toFun := hf.continuous, continuous_invFun := hg.continuous }
  exact ⟨U, ⟨hxsource, Metric.mem_ball_self hr⟩, s / 2, hr, e, rfl,
    ⟨C, hf⟩, ⟨D, hg⟩⟩

include I in
/-- Every point has an open neighborhood that contracts to that point by a locally Lipschitz
homotopy fixing the point throughout. -/
theorem exists_locallyLipschitz_contraction (x : M) :
    ∃ (U : Opens M) (hx : x ∈ U),
      ∃ h : (ContinuousMap.id U).Homotopy (ContinuousMap.const U ⟨x, hx⟩),
        LocallyLipschitz h ∧ ∀ t, h (t, ⟨x, hx⟩) = ⟨x, hx⟩ := by
  obtain ⟨U, hx, r, -, e, -, ⟨C, hC⟩, ⟨D, hD⟩⟩ :=
    exists_bilipschitz_chart_ball (I := I) x
  let xU : U := ⟨x, hx⟩
  let V := Metric.ball (extChartAt I x x) r
  let f : C(U, V) := ⟨e, e.continuous⟩
  let g : C(U, V) := ContinuousMap.const U (e xU)
  let a := ContinuousMap.Homotopy.affineOfConvex (convex_ball _ _) f g
  have ha : LocallyLipschitz a :=
    ContinuousMap.Homotopy.locallyLipschitz_affineOfConvex (convex_ball _ _)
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
  [ProperSpace E] [TopologicalSpace H] [PseudoEMetricSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I 1 M]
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
  obtain ⟨V, hxV, h, hh, hfix⟩ := exists_locallyLipschitz_contraction (I := I) xC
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
