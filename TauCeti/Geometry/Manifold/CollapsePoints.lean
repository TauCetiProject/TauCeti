/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import TauCeti.Topology.Homotopy.Homotopic.Rel
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Geometry.Manifold.Diffeomorph.Extend.Basic

/-!
# Moving finitely many points, or values of maps, on a manifold up to homotopy

This file deforms the identity of a manifold so that finitely many points are sent to a base point,
by a homotopy fixing the base point, and deforms a map from a manifold to any space so that its
values at finitely many points become a given one.

## Sending points to a base point

Let `M` be a preconnected Hausdorff topological manifold without boundary, modelled on a
finite-dimensional real normed space, and let `x₀ ∈ M`. For every finite set `S ⊆ M` there is a
continuous map `θ : M → M` which sends every point of `S` to `x₀` and is homotopic to the
identity relative to `x₀` (`Set.Finite.exists_homotopicRel_id_apply_eq`). Neither smoothness nor
a dimension hypothesis is needed.

In Morse homology with local or differential graded coefficients (Barraud–Cornea), a trajectory
between two critical points `x` and `y` is a path from `x` to `y`; to read it as a loop at the base
point one joins the critical points to `x₀` by an embedded tree `T`, collapses `T` and returns to
`M` along a homotopy inverse of the collapse `M → M ⧸ T`. The composite is a self-map of `M`,
homotopic to the identity, sending every critical point to the image of the collapsed tree. A map
`θ` as above plays this role directly at the chosen base point: composing the paths with `θ` turns
them into loops at `x₀`, as `TauCeti.mooreLoopEvaluation` does. Since the homotopy from `θ` to the
identity fixes `x₀`, composing a loop at `x₀` with `θ` changes it only by a homotopy of loops
at `x₀`.

The proof of this result has two steps.

* **Squashing a neighbourhood.** Let `z` be close to a point `y`. In the chart at `y`, the radial
  map that squashes a small ball about `z` to its centre, shrinks a larger ball onto itself and is
  the identity outside it, extends by the identity to a map `σ : M → M` that sends a
  neighbourhood of `y` to `z`. It is homotopic to the identity relative to `z` and to everything
  outside a given neighbourhood of `y` (`TauCeti.eventually_exists_homotopicRel_id_eventually_eq`).
* **Moving a point.** The points `y` admitting a map `θ ≃ id` relative to `x₀` with `θ y = x₀`
  form an open set, by composing with `σ` for `y = z = x₀`, and a closed one: a point `y ≠ x₀` is
  carried to every nearby point by such a `σ` fixing `x₀`. On a preconnected manifold every point
  is such a `y`. For a finite set, compose these maps one point at a time.

## Moving the values of a map

Let `M` be a Hausdorff manifold without boundary as above, not necessarily connected, and let
`θ : M → Y` be a continuous map to any topological space. If the values of `θ` at the points of a
finite set `S ⊆ M` are joined to `y₀ ∈ Y`, then `θ` is homotopic to a map sending every point of `S`
to `y₀` (`Set.Finite.exists_homotopic_apply_eq_of_joined`). Here no base point is fixed by the
homotopy. The same holds for a map on an open set of `M`
(`IsOpen.exists_homotopic_apply_eq_of_joined`). This provides the evaluation maps of the Morse
complexes with differential graded coefficients of open saturated regions, which have to send the
critical points in the region to the base point of `Y`.

For one point `y`, let `σ` be the squashing map above, equal to `y` near `y`. Then `θ` is homotopic
to `θ ∘ σ`, which is constant near `y`. An Urysohn function `l` with `l y = 1`, vanishing where
`σ ≠ y`, moves the value there along a path `γ` from `θ y` to `y₀`: the new map is `γ ∘ l` where
`σ = y`, and `θ ∘ σ` elsewhere. The homotopy is constant outside a given neighbourhood of `y`, so
the points of a finite set can be treated one at a time.

## Main results

* `TauCeti.eventually_exists_homotopicRel_id_eventually_eq`: for `z` near `y`, a self-map
  homotopic to the identity relative to `z` and to the complement of a neighbourhood `U` of `y`,
  constant equal to `z` near `y`.
* `TauCeti.exists_homotopicRel_id_eventually_eq`: a self-map homotopic to the identity relative
  to `x₀` and constant equal to `x₀` near `x₀`.
* `Set.Finite.exists_homotopicRel_id_apply_eq`: a self-map homotopic to the identity relative to
  `x₀` sending a given finite set to `x₀`.
* `ContinuousMap.exists_homotopicRel_compl_apply_eq_of_joined`,
  `Set.Finite.exists_homotopic_apply_eq_of_joined`: a map `M → Y` whose values at one point, or at
  finitely many points, are joined to `y₀` is homotopic to a map sending these points to `y₀`.
* `IsOpen.exists_homotopic_apply_eq_of_joined`: the same for a map on an open set of `M`.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, §2.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 3.
-/

public section

noncomputable section

open Set Filter Metric Topology
open scoped Manifold ContDiff

namespace TauCeti

section Squash

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial squashing homotopy of `E` towards `c` at time `t`: the identity at `t = 0`, it
scales `v - c` by a factor in `[0, 1]`, which is `0` on `closedBall c (r / 4)` at time `1` and `1`
outside `ball c (r / 2)` at all times. -/
private def radialSquash (c : E) (r t : ℝ) (v : E) : E :=
  c + (1 - t * (1 - min 1 (max 0 (4 * ‖v - c‖ / r - 1)))) • (v - c)

private theorem continuous_radialSquash (c : E) (r : ℝ) :
    Continuous fun p : ℝ × E ↦ radialSquash c r p.1 p.2 := by
  unfold radialSquash
  fun_prop

private theorem radialSquash_zero (c : E) (r : ℝ) (v : E) : radialSquash c r 0 v = v := by
  simp [radialSquash]

private theorem radialSquash_self (c : E) (r t : ℝ) : radialSquash c r t c = c := by
  simp [radialSquash]

/-- Outside `ball c (r / 2)` the squashing homotopy is the identity. -/
private theorem radialSquash_of_le {c : E} {r : ℝ} (hr : 0 < r) (t : ℝ) {v : E}
    (hv : r / 2 ≤ ‖v - c‖) : radialSquash c r t v = v := by
  have : 1 ≤ 4 * ‖v - c‖ / r - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hr]
    linarith
  simp [radialSquash, max_eq_right (zero_le_one.trans this), min_eq_left this]

/-- At time `1` the squashing homotopy sends `closedBall c (r / 4)` to `c`. -/
private theorem radialSquash_one_of_le {c : E} {r : ℝ} (hr : 0 < r) {v : E}
    (hv : ‖v - c‖ ≤ r / 4) : radialSquash c r 1 v = c := by
  have : 4 * ‖v - c‖ / r - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one hr]
    linarith
  simp [radialSquash, max_eq_left this]

/-- The squashing homotopy moves no point away from `c`. -/
private theorem norm_radialSquash_sub_le (c : E) (r : ℝ) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (v : E) : ‖radialSquash c r t v - c‖ ≤ ‖v - c‖ := by
  set a := min 1 (max 0 (4 * ‖v - c‖ / r - 1))
  have ha₀ : 0 ≤ a := le_min zero_le_one (le_max_left _ _)
  have ha₁ : a ≤ 1 := min_le_left _ _
  have hk₀ : 0 ≤ 1 - t * (1 - a) := by nlinarith
  have hk₁ : 1 - t * (1 - a) ≤ 1 := by nlinarith
  rw [radialSquash, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hk₀]
  exact mul_le_of_le_one_left (norm_nonneg _) hk₁

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [FiniteDimensional ℝ E]
  [BoundarylessManifold I M]

include I in
/-- **Squashing a neighbourhood of a point onto a nearby point.** Let `y` be a point of a Hausdorff
manifold without boundary modelled on a finite-dimensional real normed space, and `U` a
neighbourhood of `y`. Every point `z` close enough to `y` admits a self-map `f`, homotopic to the
identity relative to `Uᶜ ∪ {z}`, that sends a whole neighbourhood of `y` to `z`. -/
theorem eventually_exists_homotopicRel_id_eventually_eq {y : M} {U : Set M} (hU : U ∈ 𝓝 y) :
    ∀ᶠ z in 𝓝 y, ∃ f : C(M, M), f.HomotopicRel (ContinuousMap.id M) (Uᶜ ∪ {z}) ∧
      ∀ᶠ w in 𝓝 y, f w = z := by
  set e := extChartAt I y
  set c := e y
  have hy : y ∈ e.source := mem_extChartAt_source y
  -- A ball about `c` inside the interior of the chart target, carried into `U` by the chart.
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 (inter_mem (isOpen_interior.mem_nhds
    (ModelWithCorners.isInteriorPoint_iff.1
      (BoundarylessManifold.isInteriorPoint (I := I) (x := y)))) (extChartAt_preimage_mem_nhds hU))
  have hyc : e.source ∩ e ⁻¹' ball c (r / 16) ∈ 𝓝 y :=
    (isOpen_extChartAt_preimage' y isOpen_ball).mem_nhds ⟨hy, mem_ball_self (by positivity)⟩
  filter_upwards [hyc] with z hz
  set c' := e z
  have hc' : e.symm c' = z := e.left_inv hz.1
  have hKr : closedBall c' (r / 2 / 2) ⊆ ball c r :=
    closedBall_subset_ball' (by have := mem_ball.1 hz.2; linarith)
  -- The squashing homotopy towards `c'`, read in the chart at `y` and extended by the identity.
  have hF : Continuous fun p : unitInterval × M ↦
      chartExtend I (radialSquash c' (r / 2) p.1) y p.2 :=
    contMDiff_zero_iff.1 <| contMDiff_chartExtend (I' := 𝓡∂ 1)
      (Φ := fun t : unitInterval ↦ radialSquash c' (r / 2) t)
      (contMDiff_zero_iff.2 ((continuous_radialSquash c' (r / 2)).comp
        (continuous_subtypeVal.prodMap continuous_id)))
      (isCompact_closedBall c' (r / 2 / 2)) (fun p hp ↦ (hrt (hKr hp)).1)
      (fun t v hv ↦ by
        rw [mem_closedBall, dist_eq_norm] at hv ⊢
        exact (norm_radialSquash_sub_le c' (r / 2) t.property.1 t.property.2 v).trans hv)
      (fun t v hv ↦ radialSquash_of_le (half_pos hr) t (by
        rw [mem_closedBall, dist_eq_norm, not_le] at hv
        exact hv.le))
  refine ⟨⟨fun w ↦ chartExtend I (radialSquash c' (r / 2) 1) y w,
    hF.comp (Continuous.prodMk_right (1 : unitInterval))⟩, ⟨ContinuousMap.HomotopyRel.symm
    { toFun p := chartExtend I (radialSquash c' (r / 2) p.1) y p.2
      continuous_toFun := hF
      map_zero_left w := ?_
      map_one_left _ := rfl
      prop' t w hw := ?_ }⟩, ?_⟩
  · have h0 : radialSquash c' (r / 2) 0 = id := funext (radialSquash_zero c' (r / 2))
    simp only [Icc.coe_zero, h0, chartExtend_id, id, ContinuousMap.id_apply]
  · rw [ContinuousMap.coe_mk, ContinuousMap.id_apply]
    rcases hw with hwU | rfl
    · -- Points outside `U` lie outside the chart image of the moving ball, so they stay put.
      refine chartExtend_eq_self (K := closedBall c' (r / 2 / 2)) (fun v hv ↦
        radialSquash_of_le (half_pos hr) t ?_) ?_
      · rw [mem_closedBall, dist_eq_norm, not_le] at hv
        exact hv.le
      · rintro ⟨p, hp, rfl⟩
        exact hwU (hrt (hKr hp)).2
    · rw [chartExtend_of_mem hz.1, radialSquash_self, hc']
  · filter_upwards [hyc] with w hw
    have hwc' : ‖e w - c'‖ ≤ r / 2 / 4 := by
      rw [← dist_eq_norm]
      have := dist_triangle (e w) c c'
      have := mem_ball.1 hw.2
      have := mem_ball'.1 hz.2
      linarith
    rw [ContinuousMap.coe_mk, chartExtend_of_mem hw.1, radialSquash_one_of_le (half_pos hr) hwc',
      hc']

include I in
/-- **Squashing a neighbourhood of a point.** On a Hausdorff manifold without boundary modelled on a
finite-dimensional real normed space, some self-map `f` is homotopic to the identity relative to
`x₀` and sends a whole neighbourhood of `x₀` to `x₀`. -/
theorem exists_homotopicRel_id_eventually_eq (x₀ : M) :
    ∃ f : C(M, M), f.HomotopicRel (ContinuousMap.id M) {x₀} ∧ ∀ᶠ z in 𝓝 x₀, f z = x₀ := by
  obtain ⟨f, hf, hfx₀⟩ := (eventually_exists_homotopicRel_id_eventually_eq I
    (univ_mem : univ ∈ 𝓝 x₀)).self_of_nhds
  exact ⟨f, hf.mono subset_union_right, hfx₀⟩

end Squash

section Collapse

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]

variable (I) in
include I in
/-- On a preconnected manifold, every point `y` is sent to `x₀` by some self-map homotopic to the
identity relative to `x₀`. -/
private theorem exists_homotopicRel_id_apply_eq_basePoint [PreconnectedSpace M] (x₀ y : M) :
    ∃ θ : C(M, M), θ.HomotopicRel (ContinuousMap.id M) {x₀} ∧ θ y = x₀ := by
  set A := {y | ∃ θ : C(M, M), θ.HomotopicRel (ContinuousMap.id M) {x₀} ∧ θ y = x₀}
  have hx₀A : x₀ ∈ A := ⟨ContinuousMap.id M, .refl _, rfl⟩
  -- Composing with a map that squashes a neighbourhood of `x₀` shows that `A` is open.
  have hAo : IsOpen A := isOpen_iff_mem_nhds.2 fun y ⟨θ, hθ, hθy⟩ ↦ by
    obtain ⟨f, hf, hfx₀⟩ := exists_homotopicRel_id_eventually_eq I x₀
    have hfθ : (f.comp θ).HomotopicRel (ContinuousMap.id M) {x₀} := hf.comp_id hθ
    exact Filter.mem_of_superset (θ.continuous.continuousAt.preimage_mem_nhds
      (t := {z | f z = x₀}) (by rw [hθy]; exact hfx₀)) fun z hz ↦ ⟨f.comp θ, hfθ, hz⟩
  -- A point `y ≠ x₀` is sent to every nearby point by a map squashing towards it and fixing `x₀`,
  -- so `A` is closed.
  have hAc : IsClosed A := isOpen_compl_iff.1 <| isOpen_iff_mem_nhds.2 fun y hy ↦ by
    have hyx₀ : {x₀}ᶜ ∈ 𝓝 y := isClosed_singleton.isOpen_compl.mem_nhds fun h ↦
      hy (mem_singleton_iff.1 h ▸ hx₀A)
    filter_upwards [eventually_exists_homotopicRel_id_eventually_eq I hyx₀] with z ⟨f, hf, hfy⟩ hzA
    obtain ⟨θ, hθ, hθz⟩ := hzA
    refine hy ⟨θ.comp f, hθ.comp_id (hf.mono ((compl_compl _).ge.trans subset_union_left)), ?_⟩
    rw [ContinuousMap.comp_apply, hfy.self_of_nhds, hθz]
  exact eq_univ_iff_forall.1 (IsClopen.eq_univ ⟨hAc, hAo⟩ ⟨x₀, hx₀A⟩) y

variable (I) in
include I in
/-- **Sending finitely many points to a base point.** Let `M` be a preconnected Hausdorff
topological manifold without boundary, modelled through `I` on a finite-dimensional real normed
space `E`. For every finite set `S ⊆ M` and every `x₀ ∈ M`, some self-map `θ` of `M`, homotopic
to the identity relative to `x₀`, sends every point of `S` to `x₀`. -/
theorem _root_.Set.Finite.exists_homotopicRel_id_apply_eq [PreconnectedSpace M] {S : Set M}
    (hS : S.Finite) (x₀ : M) :
    ∃ θ : C(M, M), θ.HomotopicRel (ContinuousMap.id M) {x₀} ∧ ∀ s ∈ S, θ s = x₀ := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨ContinuousMap.id M, .refl _, by simp⟩
  | @insert a S _ _ ih =>
    obtain ⟨θ, hθ, hθS⟩ := ih
    obtain ⟨ψ, hψ, hψa⟩ := exists_homotopicRel_id_apply_eq_basePoint I x₀ (θ a)
    refine ⟨ψ.comp θ, ?_, ?_⟩
    · exact hψ.comp_id hθ
    · rintro s (rfl | hs)
      · exact hψa
      · rw [ContinuousMap.comp_apply, hθS s hs]
        exact hψ.mapsTo_self rfl

/-! ### Moving the values of a map at finitely many points -/

variable (I) {Y : Type*} [TopologicalSpace Y]

include I in
/-- **Moving the value of a map at one point.** Let `θ : M → Y` be a continuous map on a Hausdorff
manifold without boundary modelled on a finite-dimensional real normed space, `y` a point of `M`
whose value `θ y` is joined to `y₀`, and `U` a neighbourhood of `y`. Then `θ` is homotopic, relative
to the complement of `U`, to a map which sends `y` to `y₀`. -/
theorem _root_.ContinuousMap.exists_homotopicRel_compl_apply_eq_of_joined (θ : C(M, Y)) {y : M}
    {y₀ : Y} (h : Joined (θ y) y₀) {U : Set M} (hU : U ∈ 𝓝 y) :
    ∃ θ' : C(M, Y), θ'.HomotopicRel θ Uᶜ ∧ θ' y = y₀ := by
  classical
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨γ⟩ := h
  obtain ⟨σ, hσ, hσy⟩ := (eventually_exists_homotopicRel_id_eventually_eq I hU).self_of_nhds
  -- A function `l` which is `1` at `y` and vanishes where `σ` does not take the value `y`.
  obtain ⟨l, hl₁, hl₀, -, hl⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := y))
    (isClosed_compl_iff.2 (isOpen_interior (s := {w | σ w = y})))
    (disjoint_singleton_left.2 (not_not_intro (mem_interior_iff_mem_nhds.2 hσy)))
  have hl₀' {w : M} (hw : σ w ≠ y) : l w = 0 := hl₀ fun hw' ↦ hw (interior_subset hw')
  -- Where `σ = y`, follow `γ` up to the time `l`; elsewhere use `θ ∘ σ`.
  let G (p : unitInterval × M) : Y :=
    if σ p.2 = y then γ (p.1 * ⟨l p.2, hl p.2⟩) else θ (σ p.2)
  have hG : Continuous G := by
    have hcover : {p : unitInterval × M | σ p.2 = y} ∪ {p | l p.2 = 0} = univ :=
      eq_univ_of_forall fun p ↦ or_iff_not_imp_left.2 hl₀'
    rw [← continuousOn_univ, ← hcover]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_singleton.preimage (by fun_prop : Continuous fun p : unitInterval × M ↦ σ p.2))
      (isClosed_singleton.preimage (by fun_prop : Continuous fun p : unitInterval × M ↦ l p.2))
    · exact (by fun_prop : Continuous fun p : unitInterval × M ↦
        γ (p.1 * ⟨l p.2, hl p.2⟩)).continuousOn.congr fun p hp ↦ ite_eq_left hp
    · refine (by fun_prop : Continuous fun p : unitInterval × M ↦
        θ (σ p.2)).continuousOn.congr fun p (hp : l p.2 = 0) ↦ ?_
      by_cases hσp : σ p.2 = y
      · simp [G, hσp, hp]
      · exact ite_eq_right hσp
  -- The homotopy `G` starts at `θ ∘ σ`, and `σ` is homotopic to the identity.
  have hσθ : (θ.comp σ).HomotopicRel θ Uᶜ :=
    (hσ.mono subset_union_left).comp_continuousMap θ
  refine ⟨⟨fun w ↦ G (1, w), by fun_prop⟩, .trans ⟨ContinuousMap.HomotopyRel.symm
    { toFun := G
      continuous_toFun := hG
      map_zero_left w := ?_
      map_one_left _ := rfl
      prop' t w hw := ?_ }⟩ hσθ, ?_⟩
  · by_cases hw : σ w = y <;> simp [G, hw]
  · -- Outside `U` the map `σ` is the identity, so it does not take the value `y`.
    have hσw : σ w = w := hσ.fst_eq_snd (Or.inl hw)
    exact ite_eq_right fun h ↦ hw (by rw [← hσw, h]; exact mem_of_mem_nhds hU)
  · have hly : l y = 1 := hl₁ rfl
    simp [G, hσy.self_of_nhds, hly]

include I in
/-- **Moving the values of a map at finitely many points.** Let `θ : M → Y` be a continuous map on a
Hausdorff manifold without boundary modelled on a finite-dimensional real normed space, and `S` a
finite set of points of `M` whose values are joined to `y₀`. Then `θ` is homotopic to a map which
sends every point of `S` to `y₀`. The manifold need not be connected, and `Y` is any space. -/
theorem _root_.Set.Finite.exists_homotopic_apply_eq_of_joined {S : Set M} (hS : S.Finite)
    (θ : C(M, Y)) {y₀ : Y} (h : ∀ s ∈ S, Joined (θ s) y₀) :
    ∃ θ' : C(M, Y), θ'.Homotopic θ ∧ ∀ s ∈ S, θ' s = y₀ := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨θ, .refl θ, by simp⟩
  | @insert a S ha hS ih =>
    obtain ⟨θ₁, hθ₁, hS₁⟩ := ih fun s hs ↦ h s (mem_insert_of_mem a hs)
    -- The homotopy from `θ₁` to `θ` joins their values at `a`.
    obtain ⟨F⟩ := hθ₁
    obtain ⟨θ₂, hθ₂, ha₂⟩ := θ₁.exists_homotopicRel_compl_apply_eq_of_joined I
      (Joined.trans ⟨F.evalAt a⟩ (h a (mem_insert a S))) (hS.isClosed.isOpen_compl.mem_nhds ha)
    refine ⟨θ₂, hθ₂.homotopic.trans ⟨F⟩, ?_⟩
    rintro s (rfl | hs)
    · exact ha₂
    · rw [hθ₂.fst_eq_snd (not_not_intro hs), hS₁ s hs]

include I in
/-- **Moving the values of a map on an open set at finitely many points.** Let `W` be an open set
of a Hausdorff manifold without boundary modelled on a finite-dimensional real normed space,
`θ : W → Y` a continuous map and `S` a finite set of points of `M` such that the values of `θ` at
the points of `W` in `S` are joined to `y₀`. Then `θ` is homotopic to a map which sends every
point of `W` in `S` to `y₀`. -/
theorem _root_.IsOpen.exists_homotopic_apply_eq_of_joined {W : Set M} (hW : IsOpen W)
    {S : Set M} (hS : S.Finite) (θ : C(W, Y)) {y₀ : Y}
    (h : ∀ w : W, (w : M) ∈ S → Joined (θ w) y₀) :
    ∃ θ' : C(W, Y), θ'.Homotopic θ ∧ ∀ w : W, (w : M) ∈ S → θ' w = y₀ := by
  -- As an open set, `W` is a manifold, and finitely many of its points are in question.
  lift W to TopologicalSpace.Opens M using hW
  have hSW : {w : W | (w : M) ∈ S}.Finite := hS.preimage Subtype.val_injective.injOn
  exact hSW.exists_homotopic_apply_eq_of_joined I θ h

end Collapse

end TauCeti
