/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.CircleTimesSphere.Torus.Basic
public import TauCeti.Topology.ConnectedComponents
public import TauCeti.Topology.Order.RegionBetween
import TauCeti.Algebra.AddCircle
import TauCeti.Topology.Circle.AddCircle
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus
import Mathlib.Tactic.FinCases

/-!
# The regions of the genus-one diagram of `S¹ × S²` drawn on the torus

On the torus `T² = ℝ² / ℤ²` let `α` be the straight circle `y = 0` and, for `0 < ε < 1`, let `β`
be the graph of the height `h(x) = ε sin (2π x)` (`TauCeti.circleTimesSphereHeight`), both oriented
by increasing `x`. This is the genus-one Heegaard diagram of `S¹ × S²` drawn in
`TauCeti.LowDimTopology.Heegaard.CircleTimesSphere.Torus.Basic`, whose generators and successor
maps were compared there with those of the incidence data
`TauCeti.HeegaardRegionSystem.circleTimesSphere`. This file compares their regions.

**The equations of the curves.** A point `([x], [y])` of the torus lies on `α` exactly when
`y ∈ ℤ`, and on `β` exactly when `y - h(x) ∈ ℤ`. Since `β` lies above `α` over `0 < x < 1/2` and
below it over `1/2 < x < 1`, the complement of `α ∪ β` consists of three pieces.

**The regions.** `TauCeti.circleTimesSphereTorusRegion ε k`, for `k : Fin 3`, is the image in the
torus of an open band between two graphs over an interval of `ℝ`:

* `R₀`, the annulus `A`: the band `max (h x) 0 < y < 1 + min (h x) 0` over all of `ℝ`, between the
  upper of the two curves and the translate by `(0, 1)` of the lower one;
* `R₁`, the bigon `B₁`: the band `0 < y < h x` over `0 < x < 1/2`;
* `R₂`, the bigon `B₂`: the band `h x < y < 0` over `1/2 < x < 1`.

These three sets are open (`TauCeti.isOpen_circleTimesSphereTorusRegion`), connected
(`TauCeti.isConnected_circleTimesSphereTorusRegion`) and pairwise disjoint
(`TauCeti.pairwise_disjoint_circleTimesSphereTorusRegion`), and they cover the complement of
`α ∪ β` exactly (`TauCeti.iUnion_circleTimesSphereTorusRegion`). So they are its connected
components (`TauCeti.connectedComponentIn_eq_circleTimesSphereTorusRegion`), and `k ↦ R_k` is a
bijection from `Fin 3` onto the components (`TauCeti.circleTimesSphereTorusRegionEquiv`).

**Incidences.** The region system `circleTimesSphere r` has the regions `0, 1, 2` for `A`, `B₁`
and `B₂`, and records to which side of each arc of `α` and `β` each region lies. These labels are
those of the torus. Both curves are graphs over the `x`-axis oriented by increasing `x`, so the
vertical direction `(0, 1)` points to their left for the standard orientation of the torus. The
points of the arc of `α` from `p_a = (a/2, 0)` to `p_{1-a}`, pushed off it upwards, lie in
`R_{alphaLeft a}`, and those pushed off downwards in `R_{alphaRight a}`
(`TauCeti.HeegaardRegionSystem.eventually_mem_circleTimesSphereTorusRegion_alphaLeft`,
`TauCeti.HeegaardRegionSystem.eventually_mem_circleTimesSphereTorusRegion_alphaRight`); likewise
for the arc of `β` over `a/2 < x < a/2 + 1/2`
(`TauCeti.HeegaardRegionSystem.eventually_mem_circleTimesSphereTorusRegion_betaLeft`,
`TauCeti.HeegaardRegionSystem.eventually_mem_circleTimesSphereTorusRegion_betaRight`). Points of the
arcs are written as in `TauCeti.circleTimesSphereTorusPoint_add_notMem` and
`TauCeti.graphCircleMap_circleTimesSphereHeight_add_notMem`. A basepoint of the torus diagram off
`α ∪ β` lies in exactly one region `R_r`, and `r` is then the basepoint region of the region system
`circleTimesSphere r`.

## Main definitions

* `TauCeti.circleTimesSphereTorusRegion`: the regions `A`, `B₁`, `B₂` of the drawn diagram.
* `TauCeti.circleTimesSphereTorusRegionEquiv`: `Fin 3` is the set of connected components of the
  complement of `α ∪ β`.

## Main results

* `TauCeti.iUnion_circleTimesSphereTorusRegion`,
  `TauCeti.pairwise_disjoint_circleTimesSphereTorusRegion`: the regions partition the complement of
  `α ∪ β`.
* `TauCeti.connectedComponentIn_eq_circleTimesSphereTorusRegion`: the regions are the connected
  components of the complement of `α ∪ β`.
* `TauCeti.HeegaardRegionSystem.eventually_mem_circleTimesSphereTorusRegion_alphaLeft` and its
  three companions: the regions of `circleTimesSphere r` to either side of its arcs are those of the
  torus.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.1 (pointed Heegaard diagrams and
  their regions) and §3.1 (the genus-one diagram of `S¹ × S²`).

The construction, the sequence of results and the lifting arguments follow those of the
lens-space analogue `TauCeti.LowDimTopology.Heegaard.LensSpace.TorusRegion`, on which this
comparison is modelled.
-/

public section

noncomputable section

open Filter Function Set Topology

namespace TauCeti

/-- The point `([u], [y])` of the torus `T² = ℝ² / ℤ²`. -/
private def torusMk (p : ℝ × ℝ) : UnitAddTorus (Fin 2) :=
  ![(p.1 : UnitAddCircle), (p.2 : UnitAddCircle)]

/-- The open bands of `ℝ²` whose images in the torus are the regions of the diagram of
`S¹ × S²`. -/
private def circleTimesSphereBand (ε : ℝ) : Fin 3 → Set (ℝ × ℝ) :=
  ![regionBetween (fun x ↦ max (circleTimesSphereHeight ε x) 0)
      (fun x ↦ 1 + min (circleTimesSphereHeight ε x) 0) univ,
    regionBetween 0 (fun x ↦ circleTimesSphereHeight ε x) (Ioo 0 (1 / 2)),
    regionBetween (fun x ↦ circleTimesSphereHeight ε x) 0 (Ioo (1 / 2) 1)]

/-- **The regions of the genus-one diagram of `S¹ × S²` on the torus.** With `h(x) = ε sin (2π x)`
the height of `β`, these are the images in the torus `T² = ℝ² / ℤ²` of the open bands

* `max (h x) 0 < y < 1 + min (h x) 0`, for `k = 0`: the annulus `A`;
* `0 < y < h x` over `0 < x < 1/2`, for `k = 1`: the bigon `B₁`, where `β` lies above `α`;
* `h x < y < 0` over `1/2 < x < 1`, for `k = 2`: the bigon `B₂`, where `β` lies below `α`.

For `0 < ε < 1` these are the connected components of the complement of the straight circle `α`
of direction `(1, 0)` and the graph `β` of `h`
(`TauCeti.connectedComponentIn_eq_circleTimesSphereTorusRegion`). -/
def circleTimesSphereTorusRegion (ε : ℝ) (k : Fin 3) : Set (UnitAddTorus (Fin 2)) :=
  torusMk '' circleTimesSphereBand ε k

variable {ε : ℝ}

/-- Membership in the band of the annulus. -/
private theorem mk_mem_circleTimesSphereBand_zero {u y : ℝ} :
    (u, y) ∈ circleTimesSphereBand ε 0 ↔
      max (circleTimesSphereHeight ε u) 0 < y ∧ y < 1 + min (circleTimesSphereHeight ε u) 0 :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ u, h⟩⟩

/-- Membership in the band of the bigon `B₁`. -/
private theorem mk_mem_circleTimesSphereBand_one {u y : ℝ} :
    (u, y) ∈ circleTimesSphereBand ε 1 ↔
      u ∈ Ioo (0 : ℝ) (1 / 2) ∧ 0 < y ∧ y < circleTimesSphereHeight ε u :=
  Iff.rfl

/-- Membership in the band of the bigon `B₂`. -/
private theorem mk_mem_circleTimesSphereBand_two {u y : ℝ} :
    (u, y) ∈ circleTimesSphereBand ε 2 ↔
      u ∈ Ioo (1 / 2 : ℝ) 1 ∧ circleTimesSphereHeight ε u < y ∧ y < 0 :=
  Iff.rfl

/-- A point lies in the annulus `R₀` exactly when it has a lift `(u, y) ∈ ℝ²` with
`max (h u) 0 < y < 1 + min (h u) 0`, where `h u = ε sin (2π u)` is the height of `β`. -/
theorem mem_circleTimesSphereTorusRegion_zero_iff {x : UnitAddTorus (Fin 2)} :
    x ∈ circleTimesSphereTorusRegion ε 0 ↔
      ∃ u y : ℝ, ![(u : UnitAddCircle), (y : UnitAddCircle)] = x ∧
        max (circleTimesSphereHeight ε u) 0 < y ∧ y < 1 + min (circleTimesSphereHeight ε u) 0 :=
  ⟨fun ⟨⟨u, y⟩, h, hx⟩ ↦ ⟨u, y, hx, mk_mem_circleTimesSphereBand_zero.1 h⟩,
    fun ⟨u, y, hx, h⟩ ↦ ⟨(u, y), mk_mem_circleTimesSphereBand_zero.2 h, hx⟩⟩

/-- A point lies in the bigon `R₁` exactly when it has a lift `(u, y) ∈ ℝ²` with `0 < u < 1/2`
and `0 < y < h u`, where `h u = ε sin (2π u)` is the height of `β`. -/
theorem mem_circleTimesSphereTorusRegion_one_iff {x : UnitAddTorus (Fin 2)} :
    x ∈ circleTimesSphereTorusRegion ε 1 ↔
      ∃ u y : ℝ, ![(u : UnitAddCircle), (y : UnitAddCircle)] = x ∧ u ∈ Ioo (0 : ℝ) (1 / 2) ∧
        0 < y ∧ y < circleTimesSphereHeight ε u :=
  ⟨fun ⟨⟨u, y⟩, h, hx⟩ ↦ ⟨u, y, hx, h⟩, fun ⟨u, y, hx, h⟩ ↦ ⟨(u, y), h, hx⟩⟩

/-- A point lies in the bigon `R₂` exactly when it has a lift `(u, y) ∈ ℝ²` with `1/2 < u < 1`
and `h u < y < 0`, where `h u = ε sin (2π u)` is the height of `β`. -/
theorem mem_circleTimesSphereTorusRegion_two_iff {x : UnitAddTorus (Fin 2)} :
    x ∈ circleTimesSphereTorusRegion ε 2 ↔
      ∃ u y : ℝ, ![(u : UnitAddCircle), (y : UnitAddCircle)] = x ∧ u ∈ Ioo (1 / 2 : ℝ) 1 ∧
        circleTimesSphereHeight ε u < y ∧ y < 0 :=
  ⟨fun ⟨⟨u, y⟩, h, hx⟩ ↦ ⟨u, y, hx, h⟩, fun ⟨u, y, hx, h⟩ ↦ ⟨(u, y), h, hx⟩⟩

/-! ### Lifts to the plane -/

/-- The point `([u], [y])` does not move when `y` is translated by `1`. -/
private theorem torusMk_add_one (u y : ℝ) : torusMk (u, y + 1) = torusMk (u, y) := by
  ext i
  fin_cases i <;> simp [torusMk]

/-- Two lifts of a common point have the same image on the circle in the first coordinate, and
differ by an integer in the second. -/
private theorem exists_int_of_torusMk_eq {p q : ℝ × ℝ} (h : torusMk p = torusMk q) :
    (p.1 : UnitAddCircle) = q.1 ∧ ∃ n : ℤ, p.2 - q.2 = n :=
  ⟨congrFun h 0, UnitAddCircle.coe_eq_coe_iff.1 (congrFun h 1)⟩

/-- The map `(u, y) ↦ ([u], [y])` from `ℝ²` to the torus is open. -/
private theorem isOpenMap_torusMk : IsOpenMap torusMk := by
  have h : torusMk = (fun v : Fin 2 → ℝ ↦ fun i ↦ (v i : UnitAddCircle)) ∘
      (Homeomorph.finTwoArrow (X := ℝ)).symm := by
    ext p i
    fin_cases i <;> simp [torusMk, Homeomorph.finTwoArrow_symm_apply]
  rw [h]
  exact UnitAddTorus.isOpenQuotientMap_coe.isOpenMap.comp (Homeomorph.isOpenMap _)

/-- The map `(u, y) ↦ ([u], [y])` from `ℝ²` to the torus is continuous. -/
private theorem continuous_torusMk : Continuous torusMk := by
  unfold torusMk
  fun_prop

/-- Every point of the torus is `([u], [y])` for some `0 ≤ u < 1` and `0 ≤ y < 1`. -/
private theorem exists_torusMk_eq (x : UnitAddTorus (Fin 2)) :
    ∃ u ∈ Ico (0 : ℝ) 1, ∃ y ∈ Ico (0 : ℝ) 1, torusMk (u, y) = x := by
  obtain ⟨u, hu, hu'⟩ := AddCircle.eq_coe_Ico (x 0)
  obtain ⟨y, hy, hy'⟩ := AddCircle.eq_coe_Ico (x 1)
  refine ⟨u, hu, y, hy, ?_⟩
  ext i
  fin_cases i
  · simpa [torusMk] using hu'
  · simpa [torusMk] using hy'

/-- The height `x ↦ ε sin (2π x)` of `β`, read on `ℝ`, is continuous. -/
private theorem continuous_circleTimesSphereHeight_coe (ε : ℝ) :
    Continuous fun x : ℝ ↦ circleTimesSphereHeight ε x :=
  (circleTimesSphereHeight ε).continuous.comp continuous_quotient_mk'

/-- The height of `β` stays strictly between `-1` and `1` for `0 < ε < 1`. -/
private theorem abs_circleTimesSphereHeight_lt_one (hε : 0 < ε) (hε₁ : ε < 1)
    (θ : UnitAddCircle) : -1 < circleTimesSphereHeight ε θ ∧ circleTimesSphereHeight ε θ < 1 :=
  abs_lt.1 ((abs_circleTimesSphereHeight_le ε θ).trans_lt (by rwa [abs_of_pos hε]))

/-- The point `([u], [y])` lies on `α`, the straight circle of direction `(1, 0)`, exactly when
`[y] = 0`. -/
private theorem torusMk_mem_straightCircle_iff {p : ℝ × ℝ} :
    torusMk p ∈ range (straightCircleHom UnitAddCircle ![1, 0]) ↔ (p.2 : UnitAddCircle) = 0 := by
  rw [← AddMonoidHom.coe_range, SetLike.mem_coe]
  exact mem_straightCircle_one_zero_iff

/-- The point `([u], [y])` lies on `β`, the graph of the height `h`, exactly when `[y] = [h u]`. -/
private theorem torusMk_mem_range_graphCircleMap_iff {p : ℝ × ℝ} :
    torusMk p ∈ range (graphCircleMap (circleTimesSphereHeight ε)) ↔
      (p.2 : UnitAddCircle) = (circleTimesSphereHeight ε p.1 : UnitAddCircle) := by
  refine ⟨fun ⟨θ, hθ⟩ ↦ ?_, fun h ↦ ⟨p.1, ?_⟩⟩
  · have h₀ : θ = p.1 := by simpa [torusMk] using congrFun hθ 0
    subst h₀
    have h₁ := congrFun hθ 1
    rw [graphCircleMap_apply_one] at h₁
    exact h₁.symm
  · ext i
    fin_cases i
    · simp [torusMk]
    · simp [torusMk, h]

/-! ### The regions partition the complement of `α ∪ β` -/

/-- For every `ε`, each region `R₀`, `R₁`, `R₂` is open in the torus. -/
theorem isOpen_circleTimesSphereTorusRegion (ε : ℝ) (k : Fin 3) :
    IsOpen (circleTimesSphereTorusRegion ε k) := by
  -- Each region is the image of an open band under the open map `ℝ² → T²`.
  have hh := continuous_circleTimesSphereHeight_coe ε
  refine isOpenMap_torusMk _ ?_
  fin_cases k
  · exact isOpen_regionBetween isOpen_univ (hh.max continuous_const).continuousOn
      (continuous_const.add (hh.min continuous_const)).continuousOn
  · exact isOpen_regionBetween isOpen_Ioo continuousOn_const hh.continuousOn
  · exact isOpen_regionBetween isOpen_Ioo hh.continuousOn continuousOn_const

/-- **The regions are connected.** For `0 < ε < 1`, each region `R₀`, `R₁`, `R₂` is connected. -/
theorem isConnected_circleTimesSphereTorusRegion (hε : 0 < ε) (hε₁ : ε < 1) (k : Fin 3) :
    IsConnected (circleTimesSphereTorusRegion ε k) := by
  -- Each region is the image of a band between two strictly ordered continuous graphs over an
  -- interval.
  have hh := continuous_circleTimesSphereHeight_coe ε
  refine IsConnected.image ?_ _ continuous_torusMk.continuousOn
  fin_cases k
  · have hlt (x : ℝ) :
        max (circleTimesSphereHeight ε x) 0 < 1 + min (circleTimesSphereHeight ε x) 0 := by
      have h := abs_circleTimesSphereHeight_lt_one hε hε₁ x
      rcases le_total (circleTimesSphereHeight ε x) 0 with hle | hle
      · rw [max_eq_right hle, min_eq_left hle]
        linarith
      · rw [max_eq_left hle, min_eq_right hle]
        linarith
    exact isConnected_regionBetween isConnected_univ (hh.max continuous_const).continuousOn
      (continuous_const.add (hh.min continuous_const)).continuousOn fun x _ ↦ hlt x
  · exact isConnected_regionBetween (isConnected_Ioo (by norm_num)) continuousOn_const
      hh.continuousOn fun x hx ↦ circleTimesSphereHeight_coe_pos hε hx
  · exact isConnected_regionBetween (isConnected_Ioo (by norm_num)) hh.continuousOn
      continuousOn_const fun x hx ↦ circleTimesSphereHeight_coe_neg hε hx

/-- The annulus is disjoint from the bigons. Two lifts `(u, y)` in the annulus and `(u', y')` in a
bigon of a common point have the same height `c` of `β`, and `y - y'` is an integer. But
`max c 0 < y < 1 + min c 0`, while `0 < y' < c` in `B₁` and `c < y' < 0` in `B₂`, so that
`0 < y - y' < 1`. -/
private theorem disjoint_circleTimesSphereTorusRegion_zero (k : Fin 3) (hk : k ≠ 0) :
    Disjoint (circleTimesSphereTorusRegion ε 0) (circleTimesSphereTorusRegion ε k) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨⟨u, y⟩, hp, rfl⟩ ⟨⟨u', y'⟩, hq, hpq⟩
  obtain ⟨h₀, n, hn⟩ := exists_int_of_torusMk_eq hpq.symm
  have hH : circleTimesSphereHeight ε u = circleTimesSphereHeight ε u' := congrArg _ h₀
  dsimp only at hn
  obtain ⟨hp₀, hp₁⟩ := mk_mem_circleTimesSphereBand_zero.1 hp
  have hmax := le_max_left (circleTimesSphereHeight ε u) 0
  have hmax' := le_max_right (circleTimesSphereHeight ε u) 0
  have hmin := min_le_left (circleTimesSphereHeight ε u) 0
  have hmin' := min_le_right (circleTimesSphereHeight ε u) 0
  have hlt : (0 : ℝ) < n ∧ (n : ℝ) < 1 := by
    fin_cases k
    · exact absurd rfl hk
    · obtain ⟨-, hq₀, hq₁⟩ := mk_mem_circleTimesSphereBand_one.1 hq
      rw [← hH] at hq₁
      have := min_eq_right (hq₀.trans hq₁).le
      constructor <;> linarith
    · obtain ⟨-, hq₀, hq₁⟩ := mk_mem_circleTimesSphereBand_two.1 hq
      rw [← hH] at hq₀
      have := min_eq_left (hq₀.trans hq₁).le
      constructor <;> linarith
  have h₁ : 0 < n := by exact_mod_cast hlt.1
  have h₂ : n < 1 := by exact_mod_cast hlt.2
  omega

/-- The bigons are disjoint: the height of `β` is positive over one and negative over the other. -/
private theorem disjoint_circleTimesSphereTorusRegion_one_two :
    Disjoint (circleTimesSphereTorusRegion ε 1) (circleTimesSphereTorusRegion ε 2) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨⟨u, y⟩, hp, rfl⟩ ⟨⟨u', y'⟩, hq, hpq⟩
  obtain ⟨h₀, -⟩ := exists_int_of_torusMk_eq hpq
  have hH : circleTimesSphereHeight ε u' = circleTimesSphereHeight ε u := congrArg _ h₀
  obtain ⟨-, hp₀, hp₁⟩ := mk_mem_circleTimesSphereBand_one.1 hp
  obtain ⟨-, hq₀, hq₁⟩ := mk_mem_circleTimesSphereBand_two.1 hq
  linarith

/-- **The regions are pairwise disjoint.** For every `ε`, the regions `R₀`, `R₁`, `R₂` are
pairwise disjoint. -/
theorem pairwise_disjoint_circleTimesSphereTorusRegion (ε : ℝ) :
    Pairwise (Disjoint on (circleTimesSphereTorusRegion ε)) := by
  -- Two lifts of a common point have the same height `c` of `β` and differ vertically by an
  -- integer. In the annulus the lift lies in `(max c 0, 1 + min c 0)`, while a lift in `B₁` lies
  -- in `(0, c)` with `c > 0` and a lift in `B₂` in `(c, 0)` with `c < 0`.
  intro j k hjk
  fin_cases j <;> fin_cases k
  all_goals first
    | exact absurd rfl hjk
    | exact disjoint_circleTimesSphereTorusRegion_zero _ (by decide)
    | exact (disjoint_circleTimesSphereTorusRegion_zero _ (by decide)).symm
    | exact disjoint_circleTimesSphereTorusRegion_one_two
    | exact disjoint_circleTimesSphereTorusRegion_one_two.symm

/-- **The regions avoid `α` and `β`.** A lift `(u, y)` of a point of a region has `y ∉ ℤ` and
`y - h u ∉ ℤ`. -/
private theorem circleTimesSphereTorusRegion_subset_compl (hε : 0 < ε) (hε₁ : ε < 1) (k : Fin 3) :
    circleTimesSphereTorusRegion ε k ⊆
      (range (straightCircleHom UnitAddCircle ![1, 0]) ∪
        range (graphCircleMap (circleTimesSphereHeight ε)))ᶜ := by
  rintro _ ⟨⟨u, y⟩, hp, rfl⟩
  simp only [mem_compl_iff, mem_union, torusMk_mem_straightCircle_iff,
    torusMk_mem_range_graphCircleMap_iff, not_or]
  have hc := abs_circleTimesSphereHeight_lt_one hε hε₁ u
  have hcoe : ((0 : ℝ) : UnitAddCircle) = 0 := QuotientAddGroup.mk_zero _
  fin_cases k
  · obtain ⟨hp₀, hp₁⟩ := mk_mem_circleTimesSphereBand_zero.1 hp
    have h₁ := (le_max_left _ _).trans_lt hp₀
    have h₂ := (le_max_right _ _).trans_lt hp₀
    have h₃ := min_le_left (circleTimesSphereHeight ε u) 0
    have h₄ := min_le_right (circleTimesSphereHeight ε u) 0
    exact ⟨fun h ↦ h₂.ne (AddCircle.eq_of_coe_eq_of_abs_sub_lt (hcoe.trans h.symm)
        (abs_lt.2 ⟨by linarith, by linarith⟩)),
      fun h ↦ h₁.ne (AddCircle.eq_of_coe_eq_of_abs_sub_lt h.symm
        (abs_lt.2 ⟨by linarith, by linarith⟩))⟩
  · obtain ⟨-, hp₀, hp₁⟩ := mk_mem_circleTimesSphereBand_one.1 hp
    exact ⟨fun h ↦ hp₀.ne (AddCircle.eq_of_coe_eq_of_abs_sub_lt (hcoe.trans h.symm)
        (abs_lt.2 ⟨by linarith, by linarith⟩)),
      fun h ↦ hp₁.ne (AddCircle.eq_of_coe_eq_of_abs_sub_lt h
        (abs_lt.2 ⟨by linarith, by linarith⟩))⟩
  · obtain ⟨-, hp₀, hp₁⟩ := mk_mem_circleTimesSphereBand_two.1 hp
    exact ⟨fun h ↦ hp₁.ne (AddCircle.eq_of_coe_eq_of_abs_sub_lt (h.trans hcoe.symm)
        (abs_lt.2 ⟨by linarith, by linarith⟩)),
      fun h ↦ hp₀.ne (AddCircle.eq_of_coe_eq_of_abs_sub_lt h.symm
        (abs_lt.2 ⟨by linarith, by linarith⟩))⟩

/-- Over `0 ≤ u < 1`, the height of `β` is positive only over `0 < u < 1/2` and negative only over
`1/2 < u < 1`. -/
private theorem mem_Ioo_of_circleTimesSphereHeight (hε : 0 < ε) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    (0 < circleTimesSphereHeight ε u → u ∈ Ioo (0 : ℝ) (1 / 2)) ∧
      (circleTimesSphereHeight ε u < 0 → u ∈ Ioo (1 / 2 : ℝ) 1) := by
  have h₀ : circleTimesSphereHeight ε ((0 : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_zero, circleTimesSphereHeight_zero]
  have h₁ : circleTimesSphereHeight ε ((1 / 2 : ℝ) : UnitAddCircle) = 0 := by
    simpa using circleTimesSphereHeight_coe_div_two ε 1
  rcases hu.1.eq_or_lt with rfl | hu₀
  · rw [h₀]
    exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ absurd h (lt_irrefl 0)⟩
  rcases lt_trichotomy u (1 / 2) with hu₁ | rfl | hu₁
  · exact ⟨fun _ ↦ ⟨hu₀, hu₁⟩,
      fun h ↦ absurd h (circleTimesSphereHeight_coe_pos hε ⟨hu₀, hu₁⟩).not_gt⟩
  · rw [h₁]
    exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ absurd h (lt_irrefl 0)⟩
  · exact ⟨fun h ↦ absurd h (circleTimesSphereHeight_coe_neg hε ⟨hu₁, hu.2⟩).not_gt,
      fun _ ↦ ⟨hu₁, hu.2⟩⟩

/-- **The regions cover the complement of `α ∪ β`.** For `0 < ε < 1`, the union of the three
regions is the complement of the union of the straight circle `α` of direction `(1, 0)` and the
graph `β` of `ε sin (2π x)`. -/
theorem iUnion_circleTimesSphereTorusRegion (hε : 0 < ε) (hε₁ : ε < 1) :
    ⋃ k, circleTimesSphereTorusRegion ε k =
      (range (straightCircleHom UnitAddCircle ![1, 0]) ∪
        range (graphCircleMap (circleTimesSphereHeight ε)))ᶜ := by
  refine (iUnion_subset (circleTimesSphereTorusRegion_subset_compl hε hε₁)).antisymm
    fun x hx ↦ ?_
  -- Lift `x` to `(u, y)` with `0 ≤ u < 1` and `0 ≤ y < 1`. Then `y ≠ 0`, and `y ≠ c`, `c + 1`
  -- for the height `c = h u` of `β`; place `y` according to the sign of `c`.
  obtain ⟨u, hu, y, hy, rfl⟩ := exists_torusMk_eq x
  simp only [mem_compl_iff, mem_union, torusMk_mem_straightCircle_iff,
    torusMk_mem_range_graphCircleMap_iff, not_or] at hx
  obtain ⟨hα, hβ⟩ := hx
  have hc := abs_circleTimesSphereHeight_lt_one hε hε₁ u
  have hsign := mem_Ioo_of_circleTimesSphereHeight hε hu
  obtain ⟨c, hc_def⟩ : ∃ c, circleTimesSphereHeight ε u = c := ⟨_, rfl⟩
  rw [hc_def] at hc hsign hβ
  have hy₀ : 0 < y := hy.1.lt_of_ne fun h ↦ hα (by rw [← h, AddCircle.coe_zero])
  rw [mem_iUnion]
  rcases lt_trichotomy c 0 with hneg | rfl | hpos
  · -- `β` lies below `α`: `y` is in the annulus below `1 + c`, or in `B₂` above it.
    have hne : y ≠ 1 + c := fun h ↦ hβ (by rw [h, add_comm, AddCircle.coe_add_period])
    rcases hne.lt_or_gt with hlt | hgt
    · refine ⟨0, _, mk_mem_circleTimesSphereBand_zero.2 ?_, rfl⟩
      rw [hc_def, max_eq_right hneg.le, min_eq_left hneg.le]
      exact ⟨hy₀, hlt⟩
    · refine ⟨2, (u, y - 1), mk_mem_circleTimesSphereBand_two.2 ?_, ?_⟩
      · rw [hc_def]
        exact ⟨hsign.2 hneg, by linarith, by linarith [hy.2]⟩
      · rw [← torusMk_add_one, sub_add_cancel]
  · -- `u` lies under an intersection point of `α` and `β`: `y` is in the annulus.
    refine ⟨0, _, mk_mem_circleTimesSphereBand_zero.2 ?_, rfl⟩
    rw [hc_def, max_self, min_self, add_zero]
    exact ⟨hy₀, hy.2⟩
  · -- `β` lies above `α`: `y` is in `B₁` below `c`, or in the annulus above it.
    have hne : y ≠ c := fun h ↦ hβ (by rw [h])
    rcases hne.lt_or_gt with hlt | hgt
    · refine ⟨1, _, mk_mem_circleTimesSphereBand_one.2 ?_, rfl⟩
      rw [hc_def]
      exact ⟨hsign.1 hpos, hy₀, hlt⟩
    · refine ⟨0, _, mk_mem_circleTimesSphereBand_zero.2 ?_, rfl⟩
      rw [hc_def, max_eq_left hpos.le, min_eq_right hpos.le, add_zero]
      exact ⟨hgt, hy.2⟩

/-- **The regions are the connected components of the complement of `α ∪ β`.** For `0 < ε < 1`
and `x` in the region `R_k`, the connected component of `x` in the complement of the straight
circle `α` of direction `(1, 0)` and the graph `β` of `ε sin (2π x)` is `R_k`. -/
theorem connectedComponentIn_eq_circleTimesSphereTorusRegion (hε : 0 < ε) (hε₁ : ε < 1)
    {k : Fin 3} {x : UnitAddTorus (Fin 2)} (hx : x ∈ circleTimesSphereTorusRegion ε k) :
    connectedComponentIn (range (straightCircleHom UnitAddCircle ![1, 0]) ∪
        range (graphCircleMap (circleTimesSphereHeight ε)))ᶜ x =
      circleTimesSphereTorusRegion ε k := by
  rw [← iUnion_circleTimesSphereTorusRegion hε hε₁]
  exact (isConnected_circleTimesSphereTorusRegion hε hε₁ k).isPreconnected
    |>.connectedComponentIn_iUnion_eq (isOpen_circleTimesSphereTorusRegion ε)
      (pairwise_disjoint_circleTimesSphereTorusRegion ε) hx

/-- **The regions are the connected components.** For `0 < ε < 1`, `k ↦ R_k` is a bijection from
`Fin 3` onto the connected components of the complement of the straight circle `α` of direction
`(1, 0)` and the graph `β` of `ε sin (2π x)`: the component of `k` has the carrier `R_k`
(`TauCeti.carrierIn_circleTimesSphereTorusRegionEquiv`), and the component of a point of `R_k` is
that of `k` (`TauCeti.circleTimesSphereTorusRegionEquiv_symm_mk`). -/
def circleTimesSphereTorusRegionEquiv (hε : 0 < ε) (hε₁ : ε < 1) :
    Fin 3 ≃ ConnectedComponents
      ↥(range (straightCircleHom UnitAddCircle ![1, 0]) ∪
        range (graphCircleMap (circleTimesSphereHeight ε)))ᶜ :=
  (ConnectedComponents.equivOfIsOpenOfIsConnected (isOpen_circleTimesSphereTorusRegion ε)
    (pairwise_disjoint_circleTimesSphereTorusRegion ε) (iUnion_circleTimesSphereTorusRegion hε hε₁)
    (isConnected_circleTimesSphereTorusRegion hε hε₁)).symm

/-- The connected component of the complement of `α ∪ β` corresponding to `k : Fin 3` is the
region `R_k`. -/
@[simp]
theorem carrierIn_circleTimesSphereTorusRegionEquiv (hε : 0 < ε) (hε₁ : ε < 1) (k : Fin 3) :
    (circleTimesSphereTorusRegionEquiv hε hε₁ k).carrierIn = circleTimesSphereTorusRegion ε k :=
  ConnectedComponents.carrierIn_equivOfIsOpenOfIsConnected_symm_apply _ _ _ _ k

/-- A point of the region `R_k` lies in the connected component of the complement of `α ∪ β`
corresponding to `k : Fin 3`. -/
theorem circleTimesSphereTorusRegionEquiv_symm_mk (hε : 0 < ε) (hε₁ : ε < 1) {k : Fin 3}
    (x : ↥(range (straightCircleHom UnitAddCircle ![1, 0]) ∪
        range (graphCircleMap (circleTimesSphereHeight ε)))ᶜ)
    (hx : (x : UnitAddTorus (Fin 2)) ∈ circleTimesSphereTorusRegion ε k) :
    (circleTimesSphereTorusRegionEquiv hε hε₁).symm (.mk x) = k :=
  ConnectedComponents.equivOfIsOpenOfIsConnected_mk _ _ _ _ x hx

/-! ### The regions to either side of the arcs -/

/-- The point `p₀ + (s, δ)` of the torus is `([s], [δ])`. -/
private theorem circleTimesSphereTorusPoint_zero_add (s δ : ℝ) :
    circleTimesSphereTorusPoint 0 + ![(s : UnitAddCircle), (δ : UnitAddCircle)] =
      torusMk (s, δ) := by
  rw [circleTimesSphereTorusPoint_zero, zero_add]
  rfl

/-- The point `p₁ + (s, δ)` of the torus is `([1/2 + s], [δ])`. -/
private theorem circleTimesSphereTorusPoint_one_add (s δ : ℝ) :
    circleTimesSphereTorusPoint 1 + ![(s : UnitAddCircle), (δ : UnitAddCircle)] =
      torusMk (1 / 2 + s, δ) := by
  ext i
  fin_cases i <;> simp [torusMk]

/-- The point of `β` over `u` moved by `(0, δ)` is `([u], [h u + δ])`. -/
private theorem graphCircleMap_add_eq (u δ : ℝ) :
    graphCircleMap (circleTimesSphereHeight ε) (u : UnitAddCircle) +
        ![(0 : UnitAddCircle), (δ : UnitAddCircle)] =
      torusMk (u, circleTimesSphereHeight ε u + δ) := by
  ext i
  fin_cases i <;> simp [torusMk]

namespace HeegaardRegionSystem

/-- **The regions above the arcs of `α`.** The points pushed off the arc of `α` from `p_a` to
`p_{1-a}`, `0 < s < 1/2`, by a small `δ > 0` in its left normal direction `(0, 1)` lie in the
region `R_k` of the torus for the region `k = alphaLeft a` of `circleTimesSphere r`. -/
theorem eventually_mem_circleTimesSphereTorusRegion_alphaLeft (r : Fin 3) (hε : 0 < ε)
    (hε₁ : ε < 1) (a : Fin 2) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0,
      circleTimesSphereTorusPoint a + ![(s : UnitAddCircle), (δ : UnitAddCircle)] ∈
        circleTimesSphereTorusRegion ε ((circleTimesSphere r).alphaLeft a) := by
  rw [circleTimesSphere_alphaLeft]
  match a with
  | 0 =>
    -- `β` lies above `α`: the bigon `B₁`.
    filter_upwards [Ioo_mem_nhdsGT (circleTimesSphereHeight_coe_pos hε hs)] with δ hδ
    rw [circleTimesSphereTorusPoint_zero_add]
    exact mem_image_of_mem _ (mk_mem_circleTimesSphereBand_one.2 ⟨hs, hδ⟩)
  | 1 =>
    -- `β` lies below `α`: the annulus.
    have hu : 1 / 2 + s ∈ Ioo (1 / 2 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hc := circleTimesSphereHeight_coe_neg hε hu
    have hc₁ := (abs_circleTimesSphereHeight_lt_one hε hε₁ ((1 / 2 + s : ℝ) : UnitAddCircle)).1
    filter_upwards [Ioo_mem_nhdsGT (neg_lt_iff_pos_add'.1 hc₁)] with δ hδ
    rw [circleTimesSphereTorusPoint_one_add]
    refine mem_image_of_mem _ (mk_mem_circleTimesSphereBand_zero.2 ?_)
    rw [max_eq_right hc.le, min_eq_left hc.le]
    exact hδ

/-- **The regions below the arcs of `α`.** The points of the arc of `α` from `p_a` to `p_{1-a}`,
`0 < s < 1/2`, moved by `(0, δ)` for a small `δ < 0`, that is, pushed off in its right normal
direction `(0, -1)`, lie in the region `R_k` of the torus for the region `k = alphaRight a` of
`circleTimesSphere r`. -/
theorem eventually_mem_circleTimesSphereTorusRegion_alphaRight (r : Fin 3) (hε : 0 < ε)
    (hε₁ : ε < 1) (a : Fin 2) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∀ᶠ δ : ℝ in 𝓝[<] 0,
      circleTimesSphereTorusPoint a + ![(s : UnitAddCircle), (δ : UnitAddCircle)] ∈
        circleTimesSphereTorusRegion ε ((circleTimesSphere r).alphaRight a) := by
  rw [circleTimesSphere_alphaRight]
  match a with
  | 0 =>
    -- `β` lies above `α`: the annulus, through the lift `(s, δ + 1)`.
    have hc := circleTimesSphereHeight_coe_pos hε hs
    have hc₁ := (abs_circleTimesSphereHeight_lt_one hε hε₁ (s : UnitAddCircle)).2
    filter_upwards [Ioo_mem_nhdsLT (sub_neg.2 hc₁)] with δ hδ
    rw [circleTimesSphereTorusPoint_zero_add, ← torusMk_add_one]
    refine mem_image_of_mem _ (mk_mem_circleTimesSphereBand_zero.2 ?_)
    rw [max_eq_left hc.le, min_eq_right hc.le]
    constructor <;> linarith [hδ.1, hδ.2]
  | 1 =>
    -- `β` lies below `α`: the bigon `B₂`.
    have hu : 1 / 2 + s ∈ Ioo (1 / 2 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    filter_upwards [Ioo_mem_nhdsLT (circleTimesSphereHeight_coe_neg hε hu)] with δ hδ
    rw [circleTimesSphereTorusPoint_one_add]
    exact mem_image_of_mem _ (mk_mem_circleTimesSphereBand_two.2 ⟨hu, hδ⟩)

/-- **The regions above the arcs of `β`.** The points pushed off the arc of `β` over
`a/2 < x < a/2 + 1/2`, from `p_a` to `p_{1-a}`, by a small `δ > 0` in the direction `(0, 1)`, which
points to the left of `β`, lie in the region `R_k` of the torus for the region `k = betaLeft a` of
`circleTimesSphere r`. -/
theorem eventually_mem_circleTimesSphereTorusRegion_betaLeft (r : Fin 3) (hε : 0 < ε)
    (hε₁ : ε < 1) (a : Fin 2) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0,
      graphCircleMap (circleTimesSphereHeight ε) ((((a : ℕ) / 2 + s : ℝ)) : UnitAddCircle) +
          ![(0 : UnitAddCircle), (δ : UnitAddCircle)] ∈
        circleTimesSphereTorusRegion ε ((circleTimesSphere r).betaLeft a) := by
  rw [circleTimesSphere_betaLeft]
  match a with
  | 0 =>
    -- `β` lies above `α`: the annulus.
    rw [show (((0 : Fin 2) : ℕ) / 2 + s : ℝ) = s by simp]
    have hc := circleTimesSphereHeight_coe_pos hε hs
    have hc₁ := (abs_circleTimesSphereHeight_lt_one hε hε₁ (s : UnitAddCircle)).2
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hc₁)] with δ hδ
    rw [graphCircleMap_add_eq]
    refine mem_image_of_mem _ (mk_mem_circleTimesSphereBand_zero.2 ?_)
    rw [max_eq_left hc.le, min_eq_right hc.le]
    constructor <;> linarith [hδ.1, hδ.2]
  | 1 =>
    -- `β` lies below `α`: the bigon `B₂`.
    rw [show (((1 : Fin 2) : ℕ) / 2 + s : ℝ) = 1 / 2 + s by simp]
    have hu : 1 / 2 + s ∈ Ioo (1 / 2 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hc := circleTimesSphereHeight_coe_neg hε hu
    filter_upwards [Ioo_mem_nhdsGT (neg_pos.2 hc)] with δ hδ
    rw [graphCircleMap_add_eq]
    refine mem_image_of_mem _ (mk_mem_circleTimesSphereBand_two.2 ⟨hu, ?_, ?_⟩) <;>
      linarith [hδ.1, hδ.2]

/-- **The regions below the arcs of `β`.** The points of the arc of `β` over
`a/2 < x < a/2 + 1/2`, from `p_a` to `p_{1-a}`, moved by `(0, δ)` for a small `δ < 0`, that is,
pushed off to the right of `β`, lie in the region `R_k` of the torus for the region
`k = betaRight a` of `circleTimesSphere r`. -/
theorem eventually_mem_circleTimesSphereTorusRegion_betaRight (r : Fin 3) (hε : 0 < ε)
    (hε₁ : ε < 1) (a : Fin 2) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∀ᶠ δ : ℝ in 𝓝[<] 0,
      graphCircleMap (circleTimesSphereHeight ε) ((((a : ℕ) / 2 + s : ℝ)) : UnitAddCircle) +
          ![(0 : UnitAddCircle), (δ : UnitAddCircle)] ∈
        circleTimesSphereTorusRegion ε ((circleTimesSphere r).betaRight a) := by
  rw [circleTimesSphere_betaRight]
  match a with
  | 0 =>
    -- `β` lies above `α`: the bigon `B₁`.
    rw [show (((0 : Fin 2) : ℕ) / 2 + s : ℝ) = s by simp]
    have hc := circleTimesSphereHeight_coe_pos hε hs
    filter_upwards [Ioo_mem_nhdsLT (neg_neg_of_pos hc)] with δ hδ
    rw [graphCircleMap_add_eq]
    refine mem_image_of_mem _ (mk_mem_circleTimesSphereBand_one.2 ⟨hs, ?_, ?_⟩) <;>
      linarith [hδ.1, hδ.2]
  | 1 =>
    -- `β` lies below `α`: the annulus, through the lift `(1/2 + s, h + δ + 1)`.
    rw [show (((1 : Fin 2) : ℕ) / 2 + s : ℝ) = 1 / 2 + s by simp]
    have hu : 1 / 2 + s ∈ Ioo (1 / 2 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hc := circleTimesSphereHeight_coe_neg hε hu
    have hc₁ := (abs_circleTimesSphereHeight_lt_one hε hε₁ ((1 / 2 + s : ℝ) : UnitAddCircle)).1
    filter_upwards [Ioo_mem_nhdsLT (show -1 - circleTimesSphereHeight ε (1 / 2 + s : ℝ) < 0 by
      linarith)] with δ hδ
    rw [graphCircleMap_add_eq, ← torusMk_add_one]
    refine mem_image_of_mem _ (mk_mem_circleTimesSphereBand_zero.2 ?_)
    rw [max_eq_right hc.le, min_eq_left hc.le]
    constructor <;> linarith [hδ.1, hδ.2]

end HeegaardRegionSystem

end TauCeti
