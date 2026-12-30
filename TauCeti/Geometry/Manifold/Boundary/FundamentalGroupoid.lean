/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Geometry.Manifold.Boundary.Invariance
import TauCeti.Topology.Homotopy.Path

/-!
# The fundamental groupoid of the interior of a manifold with corners

Let `M` be a Hausdorff charted space modelled with corners, through `I`, on a finite-dimensional
real normed space: for instance a topological manifold with boundary (the half-space model
`𝓡∂ n`) or with corners. This file proves that the inclusion of the interior `I.interior M` induces
an equivalence of fundamental groupoids
(`ModelWithCorners.isEquivalence_fundamentalGroupoidMap_subtypeVal_interior`). Neither compactness
of `M` nor of its boundary, nor a collar, nor any smoothness is assumed. So every local system on
the interior, a functor out of its fundamental groupoid, extends to `M`, uniquely up to
isomorphism, by composing with an inverse equivalence; for instance the orientation local system of
the interior of a manifold with boundary extends to the whole manifold.

For the half-space model `𝓡∂ (n + 1)` with compact boundary, the stronger statement that the
inclusion of the interior is a homotopy equivalence is `TauCeti.interiorHomotopyEquiv`, proved with
a collar.

## Main results

* `ModelWithCorners.exists_homotopyRel_id_mapsTo_interior`: for a compact set `K` and a closed set
  `A` of interior points, a homotopy from the identity of `M`, fixed on `A` and through maps
  preserving the interior, to a map sending `K` into the interior.
* `ModelWithCorners.exists_mem_interior_joined`: every point is joined by a path to an interior
  point.
* `ModelWithCorners.exists_homotopic_map_subtypeVal_interior`: every path of `M` between interior
  points is homotopic, with fixed endpoints, to a path in the interior.
* `ModelWithCorners.homotopic_map_subtypeVal_interior_iff`: two paths in the interior are
  homotopic in the interior if and only if they are homotopic in `M`.
* `ModelWithCorners.isEquivalence_fundamentalGroupoidMap_subtypeVal_interior`: the inclusion of the
  interior is an equivalence of fundamental groupoids.
* `ModelWithCorners.simplyConnectedSpace_interior_inter_opens`: a Hausdorff, simply connected
  open set remains simply connected upon intersection with the manifold interior.

## Main definitions

* `ModelWithCorners.interiorFundamentalGroupoidEquivalence`: this equivalence, bundled.

## Proof

In the extended chart `e` at a point `x`, a point `z` of the range of `I` close to `e x` is moved
along the segment towards a point `c` of the interior of the range near `e x`, by the fraction
`t * max 0 (1 - dist z (e x) / r)` of the way at time `t`. Since the range of `I` is convex, every
point moved by a positive fraction lands in the interior of the range
(`Convex.add_smul_sub_mem_interior`), and since the closed ball is convex the moved points stay in
a closed ball inside the chart target. By the topological invariance of the boundary
(`ModelWithCorners.mem_interior_iff_extChartAt_mem_interior_range_of_finiteDimensional`) this
moves every point near `x` into the interior of `M` and keeps interior points in the interior.
Extended by the identity outside the compact image of the closed ball, it is a homotopy of `M`
from the identity, fixed off a prescribed neighbourhood of `x`. Composing finitely many of these
pushes, at boundary points whose neighbourhoods cover the boundary part of a compact set, pushes
that set into the interior. Applied to the image of a point, of a path between interior points,
and of a path homotopy between paths in the interior, this gives essential surjectivity, fullness
and faithfulness.
-/

public section

open Set Filter Metric Topology CategoryTheory

namespace ModelWithCorners

section ChartPush

variable {E : Type*} [NormedAddCommGroup E]

/-! ### Pushing a neighbourhood of a point into the interior, in one chart -/

/-- The fraction of the way towards the target point by which `z` is pushed: `1` at `p`, decaying
linearly to `0` at distance `r` from `p`. -/
private noncomputable def pushWeight (p : E) (r : ℝ) (z : E) : ℝ :=
  max 0 (1 - dist z p / r)

private theorem pushWeight_nonneg (p : E) (r : ℝ) (z : E) : 0 ≤ pushWeight p r z :=
  le_max_left _ _

private theorem pushWeight_le_one {r : ℝ} (hr : 0 < r) (p z : E) : pushWeight p r z ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (div_nonneg dist_nonneg hr.le))

private theorem pushWeight_pos_iff {r : ℝ} (hr : 0 < r) (p z : E) :
    0 < pushWeight p r z ↔ dist z p < r := by
  rw [pushWeight, lt_max_iff, sub_pos, div_lt_one hr]
  simp

private theorem pushWeight_eq_zero {r : ℝ} (hr : 0 < r) {p z : E} (h : r ≤ dist z p) :
    pushWeight p r z = 0 :=
  max_eq_left (sub_nonpos.2 ((one_le_div hr).2 h))

private theorem continuous_pushWeight (p : E) (r : ℝ) : Continuous (pushWeight p r) := by
  unfold pushWeight
  fun_prop

private theorem mul_pushWeight_mem_Icc {r : ℝ} (hr : 0 < r) (p z : E) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : t * pushWeight p r z ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg ht.1 (pushWeight_nonneg p r z),
    (mul_le_of_le_one_left (pushWeight_nonneg p r z) ht.2).trans (pushWeight_le_one hr p z)⟩

variable [NormedSpace ℝ E]

/-- The point `z` pushed at time `t` towards `c`, by the fraction `t * pushWeight p r z` of the
way. -/
private noncomputable def pushModel (p c : E) (r t : ℝ) (z : E) : E :=
  z + (t * pushWeight p r z) • (c - z)

private theorem continuous_pushModel (p c : E) (r : ℝ) :
    Continuous fun q : ℝ × E ↦ pushModel p c r q.1 q.2 := by
  have := continuous_pushWeight p r
  unfold pushModel
  fun_prop

private theorem pushModel_zero (p c : E) (r : ℝ) (z : E) : pushModel p c r 0 z = z := by
  simp [pushModel]

private theorem pushModel_of_le {r : ℝ} (hr : 0 < r) {p z : E} (c : E) (t : ℝ)
    (h : r ≤ dist z p) : pushModel p c r t z = z := by
  simp [pushModel, pushWeight_eq_zero hr h]

private theorem pushModel_mem_of_convex {r : ℝ} (hr : 0 < r) {p c z : E} {s : Set E}
    (hs : Convex ℝ s) (hz : z ∈ s) (hc : c ∈ s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    pushModel p c r t z ∈ s :=
  hs.add_smul_sub_mem hz hc (mul_pushWeight_mem_Icc hr p z ht)

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

/-- A point of the range of `I` pushed towards an interior point of the range stays where it is or
lands in the interior of the range. -/
private theorem pushModel_eq_or_mem_interior {r : ℝ} (hr : 0 < r) {p c z : E}
    (hz : z ∈ range I) (hc : c ∈ interior (range I)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    pushModel p c r t z = z ∨ pushModel p c r t z ∈ interior (range I) := by
  rcases (mul_pushWeight_mem_Icc hr p z ht).1.eq_or_lt with h | h
  · left
    simp [pushModel, ← h]
  · exact Or.inr (I.convex_range.add_smul_sub_mem_interior hz hc
      ⟨h, (mul_pushWeight_mem_Icc hr p z ht).2⟩)

/-- At time `1`, a point of the range of `I` at distance less than `r` from `p` is pushed into the
interior of the range. -/
private theorem pushModel_one_mem_interior {r : ℝ} (hr : 0 < r) {p c z : E} (hz : z ∈ range I)
    (hc : c ∈ interior (range I)) (hzp : dist z p < r) :
    pushModel p c r 1 z ∈ interior (range I) := by
  have h₀ := (pushWeight_pos_iff hr p z).2 hzp
  refine I.convex_range.add_smul_sub_mem_interior hz hc ⟨by simpa using h₀, ?_⟩
  simpa using pushWeight_le_one hr p z

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

open Classical in
/-- The push of `M` in the extended chart at `x`: a point `y` of the chart source is moved to the
point of `M` read as `pushModel (e x) c r t (e y)` in the chart `e`, and every other point is
fixed. -/
private noncomputable def chartPush (x : M) (c : E) (r : ℝ) (q : unitInterval × M) : M :=
  if q.2 ∈ (extChartAt I x).source then
    (extChartAt I x).symm (pushModel (extChartAt I x x) c r q.1 (extChartAt I x q.2))
  else q.2

variable {I} in
private theorem chartPush_of_mem {x : M} {c : E} {r : ℝ} {t : unitInterval} {y : M}
    (hy : y ∈ (extChartAt I x).source) :
    chartPush I x c r (t, y) =
      (extChartAt I x).symm (pushModel (extChartAt I x x) c r t (extChartAt I x y)) := by
  simp only [chartPush, hy, ↓reduceIte]

variable {I} in
private theorem chartPush_of_notMem {x : M} {c : E} {r : ℝ} {t : unitInterval} {y : M}
    (hy : y ∉ (extChartAt I x).source) : chartPush I x c r (t, y) = y := by
  simp only [chartPush, hy, ↓reduceIte]

/-- The hypotheses on the data `(c, r)` of a push in the extended chart at `x`, away from a set
`A`: the closed ball of radius `r` about `e x`, cut down to the range of `I`, lies in the chart
target and is read outside `A`, and `c` is a point of this ball in the interior of the range. -/
private structure IsPushDatum (x : M) (A : Set M) (c : E) (r : ℝ) : Prop where
  radius_pos : 0 < r
  subset_target : closedBall (extChartAt I x x) r ∩ range I ⊆
    (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Aᶜ
  target_mem_closedBall : c ∈ closedBall (extChartAt I x x) r
  target_mem_interior : c ∈ interior (range I)

variable {I}

private theorem IsPushDatum.pushModel_mem_target {x : M} {A : Set M} {c : E} {r : ℝ}
    (h : IsPushDatum I x A c r) {z : E} (hz : z ∈ (extChartAt I x).target) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    pushModel (extChartAt I x x) c r t z ∈ (extChartAt I x).target := by
  by_cases hzr : dist z (extChartAt I x x) < r
  · have hzB : z ∈ closedBall (extChartAt I x x) r ∩ range I :=
      ⟨mem_closedBall.2 hzr.le, extChartAt_target_subset_range x hz⟩
    have hrange : pushModel (extChartAt I x x) c r t z ∈ range I :=
      pushModel_mem_of_convex h.radius_pos I.convex_range hzB.2
        (interior_subset h.target_mem_interior) ht
    have hball : pushModel (extChartAt I x x) c r t z ∈ closedBall (extChartAt I x x) r :=
      pushModel_mem_of_convex h.radius_pos (convex_closedBall _ _) hzB.1 h.target_mem_closedBall ht
    exact (h.subset_target ⟨hball, hrange⟩).1
  · rwa [pushModel_of_le h.radius_pos c t (not_lt.1 hzr)]

/-- The push fixes every point outside the image in `M` of the ball of the push datum. -/
private theorem IsPushDatum.chartPush_eq_of_notMem {x : M} {A : Set M} {c : E} {r : ℝ}
    (h : IsPushDatum I x A c r) {t : unitInterval} {y : M}
    (hy : y ∉ (extChartAt I x).symm '' (closedBall (extChartAt I x x) r ∩ range I)) :
    chartPush I x c r (t, y) = y := by
  by_cases hys : y ∈ (extChartAt I x).source
  · have hfar : r ≤ dist (extChartAt I x y) (extChartAt I x x) := by
      by_contra hlt
      refine hy ⟨extChartAt I x y, ⟨mem_closedBall.2 (not_le.1 hlt).le, ?_⟩,
        (extChartAt I x).left_inv hys⟩
      exact extChartAt_target_subset_range x ((extChartAt I x).map_source hys)
    rw [chartPush_of_mem hys, pushModel_of_le h.radius_pos c _ hfar, (extChartAt I x).left_inv hys]
  · exact chartPush_of_notMem hys

private theorem IsPushDatum.continuous_chartPush [FiniteDimensional ℝ E] [T2Space M] {x : M}
    {A : Set M} {c : E} {r : ℝ} (h : IsPushDatum I x A c r) : Continuous (chartPush I x c r) := by
  set e := extChartAt I x
  set K := e.symm '' (closedBall (e x) r ∩ range I)
  have hK : IsClosed K :=
    (((isCompact_closedBall _ _).inter_right I.isClosed_range).image_of_continuousOn
      ((continuousOn_extChartAt_symm x).mono fun _ hz ↦ (h.subset_target hz).1)).isClosed
  -- On the chart source, the push is read through the chart.
  have hon : ContinuousOn (fun q : unitInterval × M ↦ e.symm (pushModel (e x) c r q.1 (e q.2)))
      (univ ×ˢ e.source) := by
    refine (continuousOn_extChartAt_symm x).comp ?_ fun q hq ↦
      h.pushModel_mem_target (e.map_source hq.2) q.1.property
    exact (continuous_pushModel (e x) c r).comp_continuousOn
      ((continuous_subtypeVal.comp continuous_fst).continuousOn.prodMk
        ((continuousOn_extChartAt x).comp continuous_snd.continuousOn
          fun (q : unitInterval × M) (hq : q ∈ univ ×ˢ e.source) ↦ hq.2))
  refine continuous_iff_continuousAt.2 fun q ↦ ?_
  by_cases hq : q.2 ∈ e.source
  · have hnhds : univ ×ˢ e.source ∈ 𝓝 q :=
      prod_mem_nhds univ_mem ((isOpen_extChartAt_source x).mem_nhds hq)
    refine (hon.continuousAt hnhds).congr (mem_of_superset hnhds fun q' hq' ↦ ?_)
    exact (chartPush_of_mem hq'.2).symm
  · -- Off the chart source, the push is the identity near `q`.
    have hqK : q.2 ∉ K := fun hqK ↦ hq <| by
      obtain ⟨z, hz, hzq⟩ := hqK
      exact hzq ▸ e.map_target (h.subset_target hz).1
    refine continuousAt_snd.congr (mem_of_superset
      ((hK.isOpen_compl.preimage continuous_snd).mem_nhds hqK) fun q' hq' ↦ ?_)
    exact (h.chartPush_eq_of_notMem hq').symm

private theorem IsPushDatum.chartPush_eq_of_mem {x : M} {A : Set M} {c : E} {r : ℝ}
    (h : IsPushDatum I x A c r) (t : unitInterval) {y : M} (hy : y ∈ A) :
    chartPush I x c r (t, y) = y := by
  refine h.chartPush_eq_of_notMem fun ⟨z, hz, hzy⟩ ↦ ?_
  exact (h.subset_target hz).2 (hzy ▸ hy)

private theorem chartPush_zero (x : M) (c : E) (r : ℝ) (y : M) :
    chartPush I x c r (0, y) = y := by
  by_cases hys : y ∈ (extChartAt I x).source
  · simp only [chartPush_of_mem hys, Set.Icc.coe_zero, pushModel_zero]
    exact (extChartAt I x).left_inv hys
  · exact chartPush_of_notMem hys

/-- The push of a point either fixes it or moves it into the interior. -/
private theorem IsPushDatum.chartPush_eq_or_mem_interior [FiniteDimensional ℝ E] {x : M}
    {A : Set M} {c : E} {r : ℝ} (h : IsPushDatum I x A c r) (t : unitInterval) (y : M) :
    chartPush I x c r (t, y) = y ∨ chartPush I x c r (t, y) ∈ I.interior M := by
  by_cases hys : y ∈ (extChartAt I x).source
  · rw [chartPush_of_mem hys]
    set e := extChartAt I x
    have hz := e.map_source hys
    have hmem := h.pushModel_mem_target hz t.property
    rcases pushModel_eq_or_mem_interior I (p := e x) h.radius_pos
      (extChartAt_target_subset_range x hz) h.target_mem_interior t.property with heq | hint
    · left
      rw [heq, e.left_inv hys]
    · right
      rw [I.mem_interior_iff_extChartAt_mem_interior_range_of_finiteDimensional (e.map_target hmem),
        e.right_inv hmem]
      exact hint
  · exact Or.inl (chartPush_of_notMem hys)

/-- At time `1`, the push moves the points read at distance less than `r` from `e x` into the
interior. -/
private theorem IsPushDatum.chartPush_one_mem_interior [FiniteDimensional ℝ E] {x : M}
    {A : Set M} {c : E} {r : ℝ} (h : IsPushDatum I x A c r) {y : M}
    (hys : y ∈ (extChartAt I x).source) (hyr : dist (extChartAt I x y) (extChartAt I x x) < r) :
    chartPush I x c r (1, y) ∈ I.interior M := by
  rw [chartPush_of_mem hys, Set.Icc.coe_one]
  set e := extChartAt I x
  have hz := e.map_source hys
  have hmem := h.pushModel_mem_target hz (t := 1) ⟨zero_le_one, le_rfl⟩
  rw [I.mem_interior_iff_extChartAt_mem_interior_range_of_finiteDimensional (e.map_target hmem),
    e.right_inv hmem]
  exact pushModel_one_mem_interior I h.radius_pos (extChartAt_target_subset_range x hz)
    h.target_mem_interior hyr

variable (I) in
/-- Every point `x` outside a closed set `A` admits a push datum. -/
private theorem exists_isPushDatum {A : Set M} (hA : IsClosed A) {x : M} (hx : x ∉ A) :
    ∃ c r, IsPushDatum I x A c r := by
  set e := extChartAt I x
  have hnhds : e.target ∩ e.symm ⁻¹' Aᶜ ∈ 𝓝[range I] (e x) := by
    refine inter_mem (extChartAt_target_mem_nhdsWithin x) ?_
    have : Aᶜ ∈ map e.symm (𝓝[range I] (e x)) := by
      rw [map_extChartAt_symm_nhdsWithin_range]
      exact hA.isOpen_compl.mem_nhds hx
    exact mem_map.1 this
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hnhds
  have hex : e x ∈ closure (interior (range I)) :=
    I.range_subset_closure_interior (extChartAt_target_subset_range x (mem_extChartAt_target x))
  obtain ⟨c, hc, hcx⟩ := Metric.mem_closure_iff.1 hex (ε / 2) (half_pos hε)
  refine ⟨c, ε / 2, half_pos hε, fun z hz ↦ hball ⟨?_, hz.2⟩, ?_, hc⟩
  · exact (closedBall_subset_ball (half_lt_self hε)) hz.1
  · rw [mem_closedBall, dist_comm]
    exact hcx.le

variable (I) in
/-- **A push at a point.** Every point `x` outside a closed set `A` has an open neighbourhood `V`
and a homotopy from the identity of `M`, fixed on `A`, through maps preserving the interior, to a
map that fixes or moves into the interior each point and moves `V` into the interior. -/
private theorem exists_homotopyRel_id_of_notMem [FiniteDimensional ℝ E] [T2Space M] {A : Set M}
    (hA : IsClosed A) {x : M} (hx : x ∉ A) :
    ∃ (φ : C(M, M)) (Φ : (ContinuousMap.id M).HomotopyRel φ A) (V : Set M), IsOpen V ∧ x ∈ V ∧
      (∀ t, MapsTo (fun y ↦ Φ (t, y)) (I.interior M) (I.interior M)) ∧
      (∀ y, φ y = y ∨ φ y ∈ I.interior M) ∧ MapsTo φ V (I.interior M) := by
  obtain ⟨c, r, h⟩ := exists_isPushDatum I hA hx
  have hcont := h.continuous_chartPush
  let φ : C(M, M) := ⟨fun y ↦ chartPush I x c r (1, y), by fun_prop⟩
  let Φ : (ContinuousMap.id M).HomotopyRel φ A :=
    { toFun := chartPush I x c r
      continuous_toFun := hcont
      map_zero_left := chartPush_zero x c r
      map_one_left := fun _ ↦ rfl
      prop' := fun t y hy ↦ h.chartPush_eq_of_mem t hy }
  refine ⟨φ, Φ, (extChartAt I x).source ∩ extChartAt I x ⁻¹' ball (extChartAt I x x) r,
    (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) isOpen_ball,
    ⟨mem_extChartAt_source x, mem_ball_self h.radius_pos⟩, fun t y hy ↦ ?_,
    h.chartPush_eq_or_mem_interior 1, fun y hy ↦ h.chartPush_one_mem_interior hy.1 hy.2⟩
  rcases h.chartPush_eq_or_mem_interior t y with heq | hint
  · exact (congrArg (· ∈ I.interior M) heq).mpr hy
  · exact hint

end ChartPush

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Composing the pushes at finitely many points `x ∈ s` gives a homotopy from the identity, fixed
on `A` and through maps preserving the interior, to a map sending every `V x` into the interior. -/
private theorem exists_homotopyRel_id_mapsTo_interior_aux {A : Set M} {S : Set M}
    (V : ∀ x ∈ S, Set M)
    (hV : ∀ x (hx : x ∈ S), ∃ (φ : C(M, M)) (Φ : (ContinuousMap.id M).HomotopyRel φ A),
      (∀ t, MapsTo (fun y ↦ Φ (t, y)) (I.interior M) (I.interior M)) ∧
      (∀ y, φ y = y ∨ φ y ∈ I.interior M) ∧ MapsTo φ (V x hx) (I.interior M))
    (s : Finset S) :
    ∃ (f : C(M, M)) (F : (ContinuousMap.id M).HomotopyRel f A),
      (∀ t, MapsTo (fun y ↦ F (t, y)) (I.interior M) (I.interior M)) ∧
      MapsTo f (⋃ x ∈ s, V x x.property) (I.interior M) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨ContinuousMap.id M, ContinuousMap.HomotopyRel.refl _ _, fun _ ↦ mapsTo_id _,
      fun y hy ↦ by simp at hy⟩
  | insert x s _ ih =>
    obtain ⟨f, F, hF, hfs⟩ := ih
    obtain ⟨φ, Φ, hΦ, hφ, hφV⟩ := hV x x.property
    -- First push near `x`, then run the previous homotopy on the pushed points.
    let G : φ.HomotopyRel (f.comp φ) A :=
      { toFun := fun q ↦ F (q.1, φ q.2)
        continuous_toFun := by fun_prop
        map_zero_left := fun y ↦ by simp
        map_one_left := fun y ↦ by simp
        prop' := fun t y hy ↦ by
          have hφy : φ y = y := (Φ.fst_eq_snd hy).symm
          simp only [ContinuousMap.coe_mk, hφy]
          exact F.eq_fst t hy }
    refine ⟨f.comp φ, Φ.trans G, fun t y hy ↦ ?_, fun y hy ↦ ?_⟩
    · dsimp only
      rw [ContinuousMap.HomotopyRel.trans_apply]
      split_ifs
      · exact hΦ _ hy
      · exact hF _ (by simpa using hΦ 1 hy)
    · have hfI : MapsTo f (I.interior M) (I.interior M) := by simpa using hF 1
      simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, mem_union] at hy
      rcases hy with hy | hy
      · exact hfI (hφV hy)
      · rcases hφ y with h | h
        · simpa [h] using hfs hy
        · exact hfI h

/-- **Pushing a compact set into the interior.** Let `M` be a Hausdorff charted space modelled
with corners on a finite-dimensional real space, `K` a compact subset of `M` and `A` a closed set
of interior points. There is a homotopy from the identity of `M`, fixed on `A`, through maps
sending the interior into the interior, to a map sending `K` into the interior. -/
theorem exists_homotopyRel_id_mapsTo_interior {K A : Set M} (hK : IsCompact K) (hA : IsClosed A)
    (hAI : A ⊆ I.interior M) :
    ∃ (f : C(M, M)) (F : (ContinuousMap.id M).HomotopyRel f A),
      (∀ t, MapsTo (fun y ↦ F (t, y)) (I.interior M) (I.interior M)) ∧
      MapsTo f K (I.interior M) := by
  set S := K ∩ I.boundary M
  have hS : IsCompact S := hK.inter_right (I.isClosed_boundary_of_finiteDimensional M)
  have hSA : ∀ x ∈ S, x ∉ A := fun x hx hxA ↦ by
    have hxb := hx.2
    rw [← I.compl_interior] at hxb
    exact hxb (hAI hxA)
  choose φ Φ V hVo hxV hΦ hφ hφV using fun x (hx : x ∈ S) ↦
    exists_homotopyRel_id_of_notMem I hA (hSA x hx)
  obtain ⟨s, hs⟩ := hS.elim_nhds_subcover' V fun x hx ↦ (hVo x hx).mem_nhds (hxV x hx)
  obtain ⟨f, F, hF, hfs⟩ := exists_homotopyRel_id_mapsTo_interior_aux I V
    (fun x hx ↦ ⟨φ x hx, Φ x hx, hΦ x hx, hφ x hx, hφV x hx⟩) s
  refine ⟨f, F, hF, fun y hy ↦ ?_⟩
  by_cases hyI : y ∈ I.interior M
  · simpa using hF 1 hyI
  · refine hfs (hs ⟨hy, ?_⟩)
    rw [← I.compl_interior]
    exact hyI

/-- **Every point is joined to the interior.** In a Hausdorff charted space modelled with corners
on a finite-dimensional real space, every point is joined by a path to an interior point. -/
theorem exists_mem_interior_joined (x : M) : ∃ y ∈ I.interior M, Joined x y := by
  obtain ⟨f, F, -, hf⟩ := I.exists_homotopyRel_id_mapsTo_interior (isCompact_singleton (x := x))
    isClosed_empty (empty_subset _)
  exact ⟨f x, hf rfl, ⟨F.toHomotopy.evalAt x⟩⟩

/-- **Paths between interior points are homotopic to paths in the interior.** In a Hausdorff
charted space modelled with corners on a finite-dimensional real space, every path of `M` between
two interior points is homotopic, with fixed endpoints, to the image of a path in the interior. -/
theorem exists_homotopic_map_subtypeVal_interior {x y : I.interior M} (γ : Path (x : M) y) :
    ∃ δ : Path x y, (δ.map continuous_subtypeVal).Homotopic γ := by
  have hA : ({(x : M), (y : M)} : Set M) ⊆ I.interior M := by
    simp [insert_subset_iff, x.property, y.property]
  obtain ⟨f, F, -, hf⟩ := I.exists_homotopyRel_id_mapsTo_interior (isCompact_range γ.continuous)
    (Set.toFinite _).isClosed hA
  have hx : (x : M) = f x := F.fst_eq_snd (by simp)
  have hy : (y : M) = f y := F.fst_eq_snd (by simp)
  let δ : Path (x : M) y := (γ.map f.continuous).cast hx hy
  have hδ : ∀ t, δ t ∈ I.interior M := fun t ↦ hf (mem_range_self t)
  refine ⟨δ.codRestrict hδ, ?_⟩
  rw [Path.map_codRestrict]
  refine (Path.homotopic_of_continuous_square (fun q ↦ F (q.1, γ q.2)) (by fun_prop)
    (fun s ↦ by simp) (fun s ↦ by simp [δ]) (fun t ↦ ?_) (fun t ↦ ?_)).symm
  · simpa using F.eq_fst t (x := (x : M)) (by simp)
  · simpa using F.eq_fst t (x := (y : M)) (by simp)

/-- **Paths in the interior are homotopic in the interior exactly when they are homotopic in `M`.**
In a Hausdorff charted space modelled with corners on a finite-dimensional real space, two paths
in the interior are homotopic, with fixed endpoints, if and only if their images in `M` are. -/
theorem homotopic_map_subtypeVal_interior_iff {x y : I.interior M} {γ₀ γ₁ : Path x y} :
    (γ₀.map continuous_subtypeVal).Homotopic (γ₁.map continuous_subtypeVal) ↔
      γ₀.Homotopic γ₁ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map (ContinuousMap.subtypeVal (I.interior M))⟩
  obtain ⟨H⟩ := h
  set A : Set M := range (Subtype.val ∘ γ₀) ∪ range (Subtype.val ∘ γ₁)
  have hA : IsClosed A :=
    ((isCompact_range (continuous_subtypeVal.comp γ₀.continuous)).union
      (isCompact_range (continuous_subtypeVal.comp γ₁.continuous))).isClosed
  have hAI : A ⊆ I.interior M :=
    union_subset (range_subset_iff.2 fun t ↦ (γ₀ t).property)
      (range_subset_iff.2 fun t ↦ (γ₁ t).property)
  obtain ⟨f, F, -, hf⟩ := I.exists_homotopyRel_id_mapsTo_interior (isCompact_range H.continuous)
    hA hAI
  have hfix : ∀ z ∈ A, f z = z := fun z hz ↦ (F.fst_eq_snd hz).symm
  have hx : f x = x := hfix _ (Or.inl ⟨0, by simp⟩)
  have hy : f y = y := hfix _ (Or.inl ⟨1, by simp⟩)
  refine Path.homotopic_of_continuous_square (fun q ↦ ⟨f (H q), hf (mem_range_self q)⟩)
    (by fun_prop) (fun s ↦ Subtype.ext ?_) (fun s ↦ Subtype.ext ?_) (fun t ↦ Subtype.ext ?_)
    (fun t ↦ Subtype.ext ?_)
  · simpa using hfix _ (Or.inl ⟨s, rfl⟩)
  · simpa using hfix _ (Or.inr ⟨s, rfl⟩)
  · simpa using hx
  · simpa using hy

/-- **The interior inclusion is an equivalence of fundamental groupoids.** In a Hausdorff
charted space modelled with corners on a finite-dimensional real space, for instance a topological
manifold with boundary, the inclusion of the interior induces an equivalence of fundamental
groupoids. -/
instance isEquivalence_fundamentalGroupoidMap_subtypeVal_interior :
    (FundamentalGroupoid.map (ContinuousMap.subtypeVal (I.interior M))).IsEquivalence where
  faithful := ⟨fun {_ _} p q hpq ↦ by
    induction p using Path.Homotopic.Quotient.ind with | mk γ₀ =>
    induction q using Path.Homotopic.Quotient.ind with | mk γ₁ =>
    exact Path.Homotopic.Quotient.eq.2
      (I.homotopic_map_subtypeVal_interior_iff.1 (Path.Homotopic.Quotient.eq.1 hpq))⟩
  full := ⟨fun {a b} p ↦ by
    induction p using Path.Homotopic.Quotient.ind with | mk γ =>
    obtain ⟨δ, hδ⟩ := I.exists_homotopic_map_subtypeVal_interior (x := a.as) (y := b.as) γ
    exact ⟨Path.Homotopic.Quotient.mk δ, Path.Homotopic.Quotient.eq.2 hδ⟩⟩
  essSurj := ⟨fun x ↦ by
    obtain ⟨y, hy, ⟨γ⟩⟩ := I.exists_mem_interior_joined x.as
    exact ⟨⟨⟨y, hy⟩⟩, ⟨(Groupoid.isoEquivHom _ _).symm (Path.Homotopic.Quotient.mk γ.symm)⟩⟩⟩

variable (M) in
/-- **The interior equivalence of fundamental groupoids.** For a Hausdorff charted space `M`
modelled with corners on a finite-dimensional real space, the equivalence
`Π₁(I.interior M) ≌ Π₁(M)` whose functor is induced by the inclusion of the interior
(`ModelWithCorners.isEquivalence_fundamentalGroupoidMap_subtypeVal_interior`). Its inverse extends
local systems on the interior to `M`. -/
noncomputable def interiorFundamentalGroupoidEquivalence :
    FundamentalGroupoid (I.interior M) ≌ FundamentalGroupoid M :=
  (FundamentalGroupoid.map (ContinuousMap.subtypeVal (I.interior M))).asEquivalence

variable (M) in
/-- The functor of the interior equivalence is induced by the inclusion of the interior. -/
@[simp]
theorem interiorFundamentalGroupoidEquivalence_functor :
    (I.interiorFundamentalGroupoidEquivalence M).functor =
      FundamentalGroupoid.map (ContinuousMap.subtypeVal (I.interior M)) :=
  (rfl)

/-- The functor of the interior equivalence sends an interior point to itself, as a point of
`M`. -/
theorem interiorFundamentalGroupoidEquivalence_functor_obj_mk (x : I.interior M) :
    (I.interiorFundamentalGroupoidEquivalence M).functor.obj (FundamentalGroupoid.mk x) =
      FundamentalGroupoid.mk (x : M) :=
  (rfl)

omit [T2Space M] in
/-- The intersection of a Hausdorff, simply connected open set with the manifold interior is
simply connected. -/
theorem simplyConnectedSpace_interior_inter_opens (u : TopologicalSpace.Opens M)
    [T2Space u] [SimplyConnectedSpace u] :
    SimplyConnectedSpace ↥(I.interior M ∩ (u : Set M)) := by
  have hInterior : SimplyConnectedSpace (I.interior u) :=
    ⟨(SimplyConnectedSpace.equiv_unit (X := u)).map
      (fun e ↦ (I.interiorFundamentalGroupoidEquivalence u).trans e)⟩
  have hImage : Subtype.val '' I.interior u = I.interior M ∩ (u : Set M) := by
    rw [I.interior_open (u := u), image_preimage_eq_inter_range, Subtype.range_coe]
  rw [← hImage]
  exact (Topology.IsEmbedding.subtypeVal.isSimplyConnected_image.mpr hInterior).simplyConnectedSpace

end ModelWithCorners
