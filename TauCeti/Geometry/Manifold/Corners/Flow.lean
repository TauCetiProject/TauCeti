/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.Geometry.Manifold.Corners.Depth
import TauCeti.Analysis.ODE.Gronwall.IntegralCurve
import TauCeti.Analysis.ODE.OrthantFlow
import TauCeti.Geometry.Manifold.Corners.Face
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Flows of vector fields tangent to the faces of a manifold with corners

Let `M` be a manifold with corners over a region model: a model with corners `J` on `ℝ^ι` whose
range is cut out by the nonnegativity of the coordinates of a set `S`, such as the quadrant or the
half-space. In the preferred chart at `x` the faces of `M` through `x` are the hyperplanes `z i = 0`
for the indices `i ∈ S` at which the coordinate of `x` vanishes. A tangent vector `v` at `x` is
tangent to all of them, that is, to the depth stratum of `x`, when `v i = 0` for these `i`
(`TauCeti.mem_range_mfderiv_subtypeVal_depthStratum_iff_of_range_eq`).

Mathlib's existence theorem for integral curves applies at interior points only. A vector field
which is tangent to the faces has integral curves through boundary points and corners as well, in
both directions of time:

* The depth is constant along every integral curve, so an integral curve stays in the stratum it
  starts in: in the interior, in the smooth part of the boundary, or in a corner of given depth.
* Near each point there is a local flow, as regular as the field, for a uniform time in both
  directions, and it preserves each of the faces.

For a field pointing inward along the boundary there is a local flow in forward time only, see
`TauCeti.exists_contMDiffOn_localFlow_of_isOutwardPointing_neg`.

## Main results

* `IsMIntegralCurveOn.depth_eq_of_range_eq`: the depth is constant along integral curves.
* `TauCeti.exists_contMDiffOn_localFlow_of_range_eq`: the local flow.

## References

* D. Joyce, *On manifolds with corners*, in Advances in Geometric Analysis, Adv. Lect. Math. 21,
  International Press, 2012, 225–258, Section 2 (depth strata and local boundary components).
  [arXiv:0910.3518](https://arxiv.org/abs/0910.3518)
-/

public section

open Filter Set Topology
open scoped ContDiff Manifold NNReal

variable {ι : Type*} [Fintype ι] {S : Set ι} {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ (EuclideanSpace ℝ ι) H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {X : (x : M) → TangentSpace J x} {V : Set M} {a : M} {n : ℕ}

namespace TauCeti

/-- The field `X` read in the preferred chart at `a`. -/
private noncomputable def chartField (X : (x : M) → TangentSpace J x) [IsManifold J 1 M] (a : M)
    (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  tangentCoordChange J ((extChartAt J a).symm z) a ((extChartAt J a).symm z)
    (X ((extChartAt J a).symm z))

private theorem chartField_extChartAt [IsManifold J 1 M] {x : M}
    (hx : x ∈ (extChartAt J a).source) :
    chartField X a (extChartAt J a x) = tangentCoordChange J x a x (X x) :=
  congrArg (fun y ↦ tangentCoordChange J y a y (X y)) ((extChartAt J a).left_inv hx)

/-- Near the image of `a`, the field read in the chart at `a` satisfies the hypotheses of
`TauCeti.ODE.exists_contDiff_localFlow_orthant`. -/
private theorem exists_mem_nhds_chartField [IsManifold J 1 M] [IsManifold J (n + 2) M]
    (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i})
    (hX : ContMDiffOn J J.tangent (n + 1) (fun x ↦ (⟨x, X x⟩ : TangentBundle J M)) V)
    (hV : V ∈ 𝓝 a) (hXS : ∀ x ∈ V, ∀ i ∈ S, J (chartAt H x x) i = 0 →
      WithLp.ofLp (p := 2) (X x) i = 0) :
    ∃ s ∈ 𝓝 (extChartAt J a a),
      s ∩ {z | ∀ i ∈ S, 0 ≤ z i} ⊆ (extChartAt J a).target ∩ (extChartAt J a).symm ⁻¹' V ∧
      ContDiffOn ℝ (n + 1) (chartField X a) (s ∩ {z | ∀ i ∈ S, 0 ≤ z i}) ∧
      ∀ z ∈ s, (∀ i ∈ S, 0 ≤ z i) → ∀ i ∈ S, z i = 0 → chartField X a z i = 0 := by
  have hdom : (extChartAt J a).target ∩ (extChartAt J a).symm ⁻¹' V ∈
      𝓝[range J] (extChartAt J a a) := by
    refine inter_mem (extChartAt_target_mem_nhdsWithin a) ?_
    simpa only [preimage_univ, univ_inter] using
      extChartAt_preimage_mem_nhdsWithin (I := J) (s := univ) (nhdsWithin_univ a ▸ hV)
  rw [hJ] at hdom
  obtain ⟨s, hs, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hdom
  have : IsManifold J ((n + 1 : ℕ∞ω) + 1) M := by
    rw [add_assoc, one_add_one_eq_two]
    infer_instance
  refine ⟨s, hs, hsub, ((Manifold.contDiffOn_trivializationAt_extChartAt_symm
    (n := (n + 1 : ℕ∞ω)) X a hX).mono hsub).congr fun z _ ↦
      (TangentBundle.trivializationAt_snd_eq_tangentCoordChange _).symm, fun z hz hzS i hi hzi ↦ ?_⟩
  obtain ⟨hzt, hzV⟩ := hsub ⟨hz, hzS⟩
  refine (ModelWithCorners.forall_tangentCoordChange_apply_eq_zero_iff hJ
    (mem_extChartAt_source _) ((extChartAt J a).map_target hzt)).2 (fun j hj hxj ↦ ?_) i hi ?_
  · exact hXS _ hzV j hj (by simpa only [extChartAt_coe, Function.comp_apply] using hxj)
  · rwa [(extChartAt J a).right_inv hzt]

/-- The coordinate flow behind `TauCeti.exists_contMDiffOn_localFlow_of_range_eq`. Under the
hypotheses of that theorem there are a `C^(n+1)` flow `Ψ` on `ℝ^ι` and a product neighbourhood
`U × (-ε, ε)` of `(a, 0)` such that for `x ∈ U` the curve `t ↦ Ψ (φ x) t`, where `φ` is the chart at
`a`, stays in the image of `V` under `φ`, solves the equation of the field read in the chart, and
stays in the faces of the chart it starts in and off the others. -/
private theorem exists_contDiff_localFlow_extChartAt [IsManifold J 1 M] [IsManifold J (n + 2) M]
    (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i})
    (hX : ContMDiffOn J J.tangent (n + 1) (fun x ↦ (⟨x, X x⟩ : TangentBundle J M)) V)
    (hV : V ∈ 𝓝 a) (hXS : ∀ x ∈ V, ∀ i ∈ S, J (chartAt H x x) i = 0 →
      WithLp.ofLp (p := 2) (X x) i = 0) :
    ∃ Ψ : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι,
      ContDiff ℝ (n + 1) (fun p : EuclideanSpace ℝ ι × ℝ ↦ Ψ p.1 p.2) ∧
      (∀ z, Ψ z 0 = z) ∧ (∀ z t u, Ψ z (t + u) = Ψ (Ψ z t) u) ∧
      ∃ U ∈ 𝓝 a, U ⊆ (extChartAt J a).source ∧ ∃ ε > 0, ∀ x ∈ U, ∀ t ∈ Ioo (-ε) ε,
        Ψ (extChartAt J a x) t ∈ (extChartAt J a).target ∩ (extChartAt J a).symm ⁻¹' V ∧
        HasDerivAt (Ψ (extChartAt J a x)) (chartField X a (Ψ (extChartAt J a x) t)) t ∧
        ∀ i ∈ S, Ψ (extChartAt J a x) t i = 0 ↔ extChartAt J a x i = 0 := by
  let φ := extChartAt J a
  have hrange (x : M) : ∀ i ∈ S, 0 ≤ φ x i := fun _ ↦
    ModelWithCorners.extChartAt_apply_nonneg_of_range_eq hJ a x
  obtain ⟨s, hs, hsV, hXs, hsS⟩ := exists_mem_nhds_chartField hJ hX hV hXS
  obtain ⟨Ψ, hΨ, hΨ0, hΨadd, hΨz, hΨn, hΨd⟩ := ODE.exists_contDiff_localFlow_orthant hXs hs hsS
  -- Pull the properties of `Ψ` near `(φ a, 0)` back to `M × ℝ` along the chart.
  have hφ : Tendsto (fun p : M × ℝ ↦ (φ p.1, p.2)) (𝓝 (a, 0)) (𝓝 (φ a, 0)) :=
    (ContinuousAt.comp (x := (a, 0)) (continuousAt_extChartAt (I := J) a)
      continuousAt_fst).prodMk_nhds continuousAt_snd
  have hs' : ∀ᶠ p in 𝓝 (φ a, (0 : ℝ)), Ψ p.1 p.2 ∈ s :=
    hΨ.continuous.continuousAt.eventually_mem (by simpa only [hΨ0] using hs)
  -- Shrink to a product neighbourhood on which they hold.
  obtain ⟨U, hU, T, hT, hUT⟩ := mem_nhds_prod_iff.1
    ((continuousAt_fst.eventually_mem (extChartAt_source_mem_nhds (I := J) a)).and
      ((hφ.eventually hs').and (hφ.eventually hΨd)))
  obtain ⟨ε, hε, hεT⟩ := Metric.mem_nhds_iff.1 hT
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hεT
  refine ⟨Ψ, hΨ, hΨ0, hΨadd, U, hU, fun x hx ↦ (hUT (mk_mem_prod hx (mem_of_mem_nhds hT))).1,
    ε, hε, fun x hx t ht ↦ ?_⟩
  obtain ⟨-, h₁, h₂⟩ := hUT (mk_mem_prod hx (hεT ht))
  -- `Ψ` preserves the orthant, so the curve stays in the domain of the inverse chart.
  exact ⟨hsV ⟨h₁, fun i hi ↦ (hΨn _ _ i hi).2 (hrange x i hi)⟩, h₂ (hrange x),
    fun i hi ↦ hΨz _ _ i hi⟩

end TauCeti

open TauCeti

/-- **The depth is constant along the integral curves of a field tangent to the faces.** Let `X` be
a vector field which is `C¹` on an open set `V` of a `C²` manifold over the region model
`{z | ∀ i ∈ S, 0 ≤ z i}`, and tangent there to the faces: in the preferred chart at `x ∈ V`, the
`i`-th coordinate of `X x` vanishes for each `i ∈ S` at which that of `x` does. Then an integral
curve of `X` in `V` on a preconnected set of times stays in one depth stratum. -/
theorem IsMIntegralCurveOn.depth_eq_of_range_eq [IsManifold J 2 M]
    (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i})
    (hX : ContMDiffOn J J.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle J M)) V) (hV : IsOpen V)
    (hXS : ∀ x ∈ V, ∀ i ∈ S, J (chartAt H x x) i = 0 →
      WithLp.ofLp (p := 2) (X x) i = 0) {γ : ℝ → M} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ X s) (hs : IsPreconnected s) (hγV : MapsTo γ s V) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ s) (ht : t ∈ s) : J.depth (γ t) = J.depth (γ t₀) := by
  classical
  have : IsManifold J 1 M := .of_le (n := 2) one_le_two
  have : IsManifold J ((0 : ℕ) + 2) M := by simpa
  -- It suffices that the depth is locally constant.
  refine hs.constant (f := fun t ↦ J.depth (γ t)) (fun r hr ↦ ?_) ht ht₀
  refine tendsto_nhds_of_eventually_eq ?_
  obtain ⟨u, hu, -, hXu, huS⟩ := exists_mem_nhds_chartField (n := 0) hJ (by simpa using hX)
    (hV.mem_nhds (hγV hr)) hXS
  obtain ⟨W, K, -, -, hWX, hWS⟩ := ODE.exists_contDiff_eventually_eq_orthant hXu hu huS
  have hsrc : ∀ᶠ t in 𝓝[s] r, γ t ∈ (extChartAt J (γ r)).source ∧
      W (extChartAt J (γ r) (γ t)) = chartField X (γ r) (extChartAt J (γ r) (γ t)) := by
    have h := (hγ r hr).continuousWithinAt
    refine (h.eventually_mem (extChartAt_source_mem_nhds _)).and ?_
    exact (((continuousAt_extChartAt (I := J) (γ r)).tendsto.comp h).eventually hWX).mono
      fun t ht ↦ ht fun _ ↦ ModelWithCorners.extChartAt_apply_nonneg_of_range_eq hJ (γ r) (γ t)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hsrc
  -- Near `r`, the curve read in the chart at `γ r` is an integral curve of `W`.
  have hcurve : IsIntegralCurveOn (extChartAt J (γ r) ∘ γ) (fun _ ↦ W) (Metric.ball r ε ∩ s) := by
    intro t ht
    obtain ⟨h₁, h₂⟩ := hball ht
    have h := (hγ t ht.2).hasDerivWithinAt_extChartAt_comp h₁
    exact (h.mono inter_subset_right).congr_deriv (h₂.trans (chartField_extChartAt h₁)).symm
  have hconn : IsPreconnected (Metric.ball r ε ∩ s) :=
    (((convex_ball r ε).ordConnected).inter hs.ordConnected).isPreconnected
  filter_upwards [Metric.mem_nhdsWithin_iff.2 ⟨ε, hε, subset_rfl⟩] with t ht
  have hsrc' : γ t ∈ (chartAt H (γ r)).source := by simpa using (hball ht).1
  refine ModelWithCorners.depth_eq_of_forall_chartAt_apply_eq_zero_iff two_ne_zero hJ hsrc'
    (mem_chart_source H (γ r)) fun i hi ↦ ?_
  simpa only [extChartAt_coe, Function.comp_apply, EuclideanSpace.coe_proj] using
    hcurve.apply_eq_zero_iff hconn (EuclideanSpace.proj i)
      (fun z ↦ by simpa only [EuclideanSpace.coe_proj, Real.norm_eq_abs] using hWS z i hi)
      ⟨Metric.mem_ball_self hε, hr⟩ ht

/-- **The local flow of a field tangent to the faces.** Let `X` be a vector field which is `C^(n+1)`
on a neighbourhood `V` of a point `a`, possibly a boundary point or a corner, of a `C^(n+2)`
manifold over the region model `{z | ∀ i ∈ S, 0 ≤ z i}`, and tangent there to the faces: in the
preferred chart at `x ∈ V`, the `i`-th coordinate of `X x` vanishes for each `i ∈ S` at which that
of `x` does. Then there are a neighbourhood `U` of `a`, a time `ε > 0`, and a family `Φ x t`,
jointly `C^(n+1)` on `U × (-ε, ε)`, such that for `x ∈ U` the curve `t ↦ Φ x t` starts at `x` and is
an integral curve of `X` in `V`, and `Φ x (t + u) = Φ (Φ x t) u`. The flow preserves the faces of
the chart at `a`, and the depth. -/
theorem TauCeti.exists_contMDiffOn_localFlow_of_range_eq [IsManifold J 1 M] [IsManifold J (n + 2) M]
    (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i})
    (hX : ContMDiffOn J J.tangent (n + 1) (fun x ↦ (⟨x, X x⟩ : TangentBundle J M)) V)
    (hV : V ∈ 𝓝 a) (hXS : ∀ x ∈ V, ∀ i ∈ S, J (chartAt H x x) i = 0 →
      WithLp.ofLp (p := 2) (X x) i = 0) :
    ∃ U ∈ 𝓝 a, ∃ ε > 0, ∃ Φ : M → ℝ → M,
      ContMDiffOn (J.prod 𝓘(ℝ)) J (n + 1) (fun p : M × ℝ ↦ Φ p.1 p.2) (U ×ˢ Ioo (-ε) ε) ∧
      ∀ x ∈ U, Φ x 0 = x ∧ IsMIntegralCurveOn (Φ x) X (Ioo (-ε) ε) ∧
        ∀ t ∈ Ioo (-ε) ε, Φ x t ∈ V ∩ (chartAt H a).source ∧
          (∀ u, Φ x (t + u) = Φ (Φ x t) u) ∧
          (∀ i ∈ S, J (chartAt H a (Φ x t)) i = 0 ↔ J (chartAt H a x) i = 0) ∧
          J.depth (Φ x t) = J.depth x := by
  have : IsManifold J (n + 1) M := .of_le (n := (n + 2 : ℕ∞ω)) (by gcongr; exact one_le_two)
  let φ := extChartAt J a
  -- The flow is the coordinate flow `Ψ`, read through the chart `φ` at `a`.
  obtain ⟨Ψ, hΨ, hΨ0, hΨadd, U, hU, hUφ, ε, hε, h⟩ :=
    exists_contDiff_localFlow_extChartAt hJ hX hV hXS
  refine ⟨U, hU, ε, hε, fun x t ↦ φ.symm (Ψ (φ x) t), ?_, fun x hx ↦ ⟨?_, ?_, fun t ht ↦ ?_⟩⟩
  · -- Regularity: the chart, then the coordinate flow, then the inverse chart.
    have hchart : ContMDiffOn (J.prod 𝓘(ℝ)) 𝓘(ℝ, EuclideanSpace ℝ ι × ℝ) (n + 1)
        (fun p : M × ℝ ↦ (φ p.1, p.2)) (U ×ˢ Ioo (-ε) ε) :=
      ((contMDiffOn_extChartAt (n := (n + 1 : ℕ∞ω))).comp contMDiff_fst.contMDiffOn fun p hp ↦ by
        rw [mem_preimage, ← extChartAt_source J]
        exact hUφ hp.1).prodMk_space contMDiff_snd.contMDiffOn
    exact (contMDiffOn_extChartAt_symm a).comp (hΨ.contMDiff.comp_contMDiffOn hchart)
      fun p hp ↦ (h p.1 hp.1 p.2 hp.2).1.1
  · -- Initial value.
    simp only [hΨ0]
    exact φ.left_inv (hUφ hx)
  · -- Integral curve of `X`: read the equation of the coordinate flow in the chart.
    exact IsMIntegralCurveOn.of_extChartAt_symm_of_hasDerivWithinAt
      (fun t ht ↦ (h x hx t ht).2.1.hasDerivWithinAt) fun t ht ↦ (h x hx t ht).1.1
  · -- The curve stays in `V` and in the chart domain; group law, faces and depth.
    obtain ⟨⟨htarget, htV⟩, -, hzero⟩ := h x hx t ht
    have hsrc : φ.symm (Ψ (φ x) t) ∈ (chartAt H a).source := by
      simpa [φ] using φ.map_target htarget
    have hinv : φ (φ.symm (Ψ (φ x) t)) = Ψ (φ x) t := φ.right_inv htarget
    have hface (i : ι) (hi : i ∈ S) :
        J (chartAt H a (φ.symm (Ψ (φ x) t))) i = 0 ↔ J (chartAt H a x) i = 0 := by
      have h : φ (φ.symm (Ψ (φ x) t)) i = 0 ↔ φ x i = 0 := by
        rw [hinv]
        exact hzero i hi
      simpa only [φ, extChartAt_coe, Function.comp_apply] using h
    refine ⟨⟨htV, hsrc⟩, fun u ↦ ?_, hface,
      ModelWithCorners.depth_eq_of_forall_chartAt_apply_eq_zero_iff (r := 1) one_ne_zero hJ hsrc
        (by simpa [φ] using hUφ hx) hface⟩
    simp only [hinv, hΨadd]
