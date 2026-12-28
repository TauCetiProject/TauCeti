/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
public import TauCeti.Topology.Homotopy.Affine
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.Riemannian.DerivativeBound
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Bi-Lipschitz convex charts for Riemannian manifolds with corners

Every neighborhood of a point of a Riemannian manifold, including boundary and corner points,
contains an open neighborhood of that point on which its extended chart is a bi-Lipschitz
homeomorphism onto a small centered ball intersected with the convex model range.
Straight-line homotopies in that convex set give locally Lipschitz contractions fixing the
centre. Both results use the extended Riemannian distance, so they need no connectedness
assumption on the manifold.

The pairwise forward and inverse chart estimates are
`TauCeti.Manifold.exists_open_enorm_apply_extChartAt_sub_le` and
`TauCeti.Manifold.exists_open_edist_le_mul_edist_extChartAt_tangentSpace`.

## Main results

* `TauCeti.Manifold.exists_bilipschitz_chart_ball_inter_range`: inside any given neighborhood, a
  bi-Lipschitz extended chart onto a small centered ball intersected with the model range.
* `Bundle.ContinuousRiemannianMetric.exists_extChartAt_bilipschitz_and_norm_mvfderiv_le`:
  near its centre, an extended chart is bi-Lipschitz, and its differential and the inverse of its
  differential are bounded for any given continuous Riemannian metric.
* `TauCeti.Manifold.exists_locallyLipschitz_contraction`: inside any given neighborhood, a locally
  Lipschitz contraction of an open neighborhood to its centre, fixing the centre.
-/

public noncomputable section

open Bundle Filter Function Manifold Metric Set TopologicalSpace Topology
open scoped ENNReal Manifold NNReal

namespace TauCeti.Manifold

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [PseudoEMetricSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Every neighborhood `s` of a point `x` contains an open neighborhood of `x` inside the source of
its extended chart on which that chart is a bi-Lipschitz homeomorphism onto a small centered ball
intersected with the model range. -/
theorem exists_bilipschitz_chart_ball_inter_range {x : M} {s : Set M} (hs : s ∈ 𝓝 x) :
    ∃ U : Opens M, x ∈ U ∧ (U : Set M) ⊆ (extChartAt I x).source ∧ (U : Set M) ⊆ s ∧ ∃ r > 0,
      ∃ e : U ≃ₜ (ball (extChartAt I x x) r ∩ range I : Set E),
        (∀ y, (e y : E) = extChartAt I x y) ∧
        (∃ C, LipschitzWith C e) ∧ (∃ D, LipschitzWith D e.symm) := by
  let c := extChartAt I x
  let T := trivializationAt E (fun w : M ↦ TangentSpace I w) x
  -- At the centre, the trivialization is the identity on coordinates, between the model norm
  -- and the Riemannian norm of the tangent space.
  let A : TangentSpace I x →L[ℝ] E := T.continuousLinearMapAt ℝ x
  have hA (v : E) : A v = v := continuousLinearMapAt_trivializationAt_self (I := I) x v
  obtain ⟨U₁, hU₁, hxU₁, h₁⟩ :=
    exists_open_enorm_apply_extChartAt_sub_le (I := I) (F := E) x one_lt_two
  obtain ⟨U₂, hU₂, hxU₂, h₂⟩ :=
    exists_open_edist_le_mul_edist_extChartAt_tangentSpace (I := I) x (r := 2) one_lt_two
  have hxsource : x ∈ c.source := mem_extChartAt_source x
  obtain ⟨r, hr, hsmall⟩ := exists_ball_inter_range_subset_extChartAt (I := I)
    (inter_mem hs (inter_mem (hU₁.mem_nhds hxU₁) (hU₂.mem_nhds hxU₂)))
  let V := ball (c x) r ∩ range I
  let U : Opens M := ⟨c.source ∩ c ⁻¹' ball (c x) r,
    (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
      isOpen_ball⟩
  let f (y : U) : V := ⟨c y, y.property.2,
    extChartAt_target_subset_range x (c.map_source y.property.1)⟩
  let g (z : V) : U := by
    have hz := (hsmall z.property).1
    exact ⟨c.symm z, c.map_target hz, by simpa only [mem_preimage, c.right_inv hz]
      using z.property.1⟩
  have hU (y : U) : (y : M) ∈ s ∩ (U₁ ∩ U₂) := by
    have h := (hsmall (f y).property).2
    simpa only [mem_preimage, f, c, (extChartAt I x).left_inv y.property.1] using h
  have hf : LipschitzWith (2 * ‖A‖₊) f := fun y z ↦ by
    have h := h₁ y (hU y).2.1 z (hU z).2.1 A
    rw [hA, ← eDist_eq_eNorm_sub, edist_comm] at h
    simpa [Subtype.edist_eq, f, c, eNorm_eq_nnNorm] using h
  let Ts := T.symmL ℝ x
  have hg : LipschitzWith (2 * ‖Ts‖₊) g := fun a b ↦ by
    have h := h₂ _ (hU (g a)).2.2 _ (hU (g b)).2.2
    have hca : extChartAt I x (g a) = a := c.right_inv (hsmall a.property).1
    have hcb : extChartAt I x (g b) = b := c.right_inv (hsmall b.property).1
    rw [hca, hcb] at h
    rw [Subtype.edist_eq, Subtype.edist_eq, ENNReal.coe_mul, mul_assoc]
    exact h.trans (by gcongr; exact Ts.lipschitzWith.edist_le_mul (a : E) b)
  let e : U ≃ₜ V :=
    { toFun := f, invFun := g
      left_inv := fun y ↦ Subtype.ext (c.left_inv y.property.1)
      right_inv := fun z ↦ Subtype.ext (c.right_inv (hsmall z.property).1)
      continuous_toFun := hf.continuous, continuous_invFun := hg.continuous }
  exact ⟨U, ⟨hxsource, mem_ball_self hr⟩, inter_subset_left, fun y hy ↦ (hU ⟨y, hy⟩).1, r, hr,
    e, fun _ ↦ rfl, ⟨_, hf⟩, ⟨_, hg⟩⟩

/-- Every point `p` has an open neighbourhood in the source of the extended chart at `p` on which
the chart is bi-Lipschitz for the distance of `M`, and on which its differential and the inverse of
its differential are bounded for a second continuous Riemannian metric `g`, which need not define
the distance. One constant `K` serves for all these bounds. -/
theorem _root_.Bundle.ContinuousRiemannianMetric.exists_extChartAt_bilipschitz_and_norm_mvfderiv_le
    (g : ContinuousRiemannianMetric E (TangentSpace I : M → Type _)) (p : M) :
    ∃ (K : ℝ≥0) (O : Set M), IsOpen O ∧ p ∈ O ∧ O ⊆ (extChartAt I p).source ∧
      (∀ y ∈ O, ∀ z ∈ O, edist (extChartAt I p y) (extChartAt I p z) ≤ K * edist y z ∧
        edist y z ≤ K * edist (extChartAt I p y) (extChartAt I p z)) ∧
      ∀ y ∈ O, ∀ v : TangentSpace I y,
        ‖mvfderiv I (extChartAt I p) y v‖ ≤ K * √(g.inner y v v) ∧
          √(g.inner y v v) ≤ K * ‖mvfderiv I (extChartAt I p) y v‖ := by
  obtain ⟨K₁, h₁⟩ := g.exists_eventually_norm_mvfderiv_extChartAt_le p
  obtain ⟨U, hpU, hUs, hU, _, _, e, he, ⟨C, hC⟩, ⟨D, hD⟩⟩ :=
    exists_bilipschitz_chart_ball_inter_range (I := I) h₁
  refine ⟨max K₁ (max C D), U, U.isOpen, hpU, hUs, fun y hy z hz ↦ ⟨?_, ?_⟩, fun y hy v ↦ ⟨?_, ?_⟩⟩
  · have h := hC ⟨y, hy⟩ ⟨z, hz⟩
    rw [Subtype.edist_eq, he, he, Subtype.edist_eq] at h
    exact h.trans (by gcongr; exact (le_max_left _ _).trans (le_max_right _ _))
  · have h := hD (e ⟨y, hy⟩) (e ⟨z, hz⟩)
    rw [e.symm_apply_apply, e.symm_apply_apply, Subtype.edist_eq, Subtype.edist_eq, he, he] at h
    exact h.trans (by gcongr; exact (le_max_right _ _).trans (le_max_right _ _))
  · exact (hU hy v).1.trans (by gcongr; exact le_max_left _ _)
  · exact (hU hy v).2.trans (by gcongr; exact le_max_left _ _)

variable (I) in
include I in
/-- Every neighborhood `s` of a point `x`, including boundary and corner points, contains an open
neighborhood of `x` with a locally Lipschitz contraction to `x` fixing it at all times. -/
theorem exists_locallyLipschitz_contraction {x : M} {s : Set M} (hs : s ∈ 𝓝 x) :
    ∃ (U : Opens M) (hx : x ∈ U), (U : Set M) ⊆ s ∧
      ∃ h : (ContinuousMap.id U).Homotopy (ContinuousMap.const U ⟨x, hx⟩),
        LocallyLipschitz h ∧ ∀ t, h (t, ⟨x, hx⟩) = ⟨x, hx⟩ := by
  obtain ⟨U, hx, -, hUs, r, -, e, -, ⟨C, hC⟩, ⟨D, hD⟩⟩ :=
    exists_bilipschitz_chart_ball_inter_range (I := I) hs
  let xU : U := ⟨x, hx⟩
  let V := ball (extChartAt I x x) r ∩ range I
  have hconvex : Convex ℝ V := (convex_ball _ _).inter I.convex_range
  let f : C(U, V) := e.toContinuousMap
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
  -- The homotopy `h` is defined above as `e.symm ∘ a`.
  have hh (p : unitInterval × U) : h p = e.symm (a p) := rfl
  -- `f` is `e` as a continuous map, so both sides are `e xU`.
  have hfg : f xU = g xU := (ContinuousMap.const_apply _ _).symm
  refine ⟨U, hx, hUs, h, hD.locallyLipschitz.comp ha, fun t ↦ ?_⟩
  rw [hh, ContinuousMap.Homotopy.affineOfConvex_eq_of_eq _ _ hfg]
  exact e.symm_apply_apply xU

end TauCeti.Manifold
