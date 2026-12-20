/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Trefoil.Torus.Basic
public import TauCeti.Topology.ConnectedComponents
public import TauCeti.Topology.Order.RegionBetween
public import TauCeti.Topology.Instances.AddCircle.UnitAddTorus
import TauCeti.Algebra.AddCircle
import TauCeti.Topology.Homeomorph.RegionBetween
import TauCeti.Topology.Homeomorph.SetCongr
import TauCeti.Topology.Maps.IsOpenMap
import TauCeti.Topology.Circle.AddCircle
import Mathlib.Tactic.FinCases

/-!
# The regions of the genus-one diagram of the trefoil drawn on the torus

On the torus `T² = ℝ² / ℤ²` let `α` be the straight circle `y = 0` and let `β` be the image of
`t ↦ (t, H t)`, where `H t = t - sin (2π t) / 4` (`t + TauCeti.circleTimesSphereHeight (-1/4) t`)
is the lifted height of `β` (`TauCeti.trefoilBetaMap`). This is the genus-one doubly pointed diagram
of the trefoil drawn in `TauCeti.LowDimTopology.Heegaard.Trefoil.Torus.Basic`, whose generators and
successor maps were compared there with those of the incidence data
`TauCeti.HeegaardRegionSystem.trefoil`. This file compares their regions.

**The equations of the curves.** A point `([x], [y])` of the torus lies on `α` exactly when
`y ∈ ℤ`, and on `β` exactly when `y - H x ∈ ℤ`. Since `H (x + 1) = H x + 1`, the lifts of `β` to
the plane are the graphs of `H + n`, `n ∈ ℤ`, and those of `α` the lines `y = n`.

**The regions.** `TauCeti.trefoilTorusRegion k`, for `k : Fin 3`, is the image in the torus of an
open band between two graphs over an interval of `ℝ`:

* `R₀`, the disc `R` with eight corners: the band `max (H x) 0 < y < 1 + min (H x) 0` over
  `-3/4 < x < 3/4`. Its fibre over `x` runs from the higher of the lifts `y = 0` of `α` and
  `y = H x` of `β` to the lower of their translates by `(0, 1)`; as `x → ±3/4` it shrinks to the
  corner at `x₁` and its translate by `(-1, -1)`;
* `R₁`, the bigon `B_w`: the band `1 < y < H x` over `3/4 < x < 1`, between `α` translated by
  `(0, 1)` and the rainbow of `β` above it;
* `R₂`, the bigon `B_z`: the band `H x < y < 0` over `0 < x < 1/4`, between the rainbow of `β`
  below `α` and `α`.

These three sets are open (`TauCeti.isOpen_trefoilTorusRegion`), connected
(`TauCeti.isConnected_trefoilTorusRegion`) and pairwise disjoint
(`TauCeti.pairwise_disjoint_trefoilTorusRegion`), and they cover the complement of `α ∪ β` exactly
(`TauCeti.iUnion_trefoilTorusRegion`). So they are its connected components
(`TauCeti.connectedComponentIn_eq_trefoilTorusRegion`), and `k ↦ R_k` is a bijection from `Fin 3`
onto the components (`TauCeti.trefoilTorusRegionEquiv`).

The key to disjointness is that a lift `(x, y)` of a point of `R_k` has `y` in the unit interval
above `0`, `1`, `-1` for `k = 0, 1, 2`, and `y - H x` in the unit interval above `0`, `-1`, `0`.
Two lifts of one point differ by an integer vector, and these two constraints determine it.

**The regions are three discs.** The map `ℝ² → T²` is injective on each of the three bands, by the
same constraints, so each region is homeomorphic to its band and hence to an open rectangle
(`TauCeti.trefoilTorusRegionZeroHomeomorph`, `TauCeti.trefoilTorusRegionOneHomeomorph`,
`TauCeti.trefoilTorusRegionTwoHomeomorph`). This is the topology behind the Euler characteristic
`χ = 1` of each region, with which the Maslov indices of the domains of `trefoil b` are computed
(`TauCeti.HeegaardRegionSystem.maslovIndex_trefoil_single_two`).

**Incidences.** The region system `trefoil b` has the regions `0, 1, 2` for `R`, `B_w` and `B_z`,
and records to which side of each arc of `α` and `β` each region lies. These labels are those of
the torus. Both curves are graphs over the `x`-axis oriented by increasing `x`, so the vertical
direction `(0, 1)` points to their left for the standard orientation of the torus. The points of
the arc of `α` from `x_a` to `x_{a + 1}`, pushed off it upwards, lie in `R_{alphaLeft a}`, and those
pushed off downwards in `R_{alphaRight a}`
(`TauCeti.HeegaardRegionSystem.eventually_mem_trefoilTorusRegion_alphaLeft`,
`TauCeti.HeegaardRegionSystem.eventually_mem_trefoilTorusRegion_alphaRight`); likewise for the arc
of `β` from `x_a` to `x_{a + 1}`
(`TauCeti.HeegaardRegionSystem.eventually_mem_trefoilTorusRegion_betaLeft`,
`TauCeti.HeegaardRegionSystem.eventually_mem_trefoilTorusRegion_betaRight`). The arcs are
parametrized as in `TauCeti.trefoilTorusPoint_add_notMem` and `TauCeti.trefoilBetaMap_add_notMem`.
A point of the torus off `α ∪ β` lies in exactly one region `R_r`, and `r` is then the basepoint
region of the region system `trefoil b`; the doubly pointed diagram `trefoil ![1, 2]` places `w` in
`B_w` and `z` in `B_z`.

## Main definitions

* `TauCeti.trefoilTorusRegion`: the regions `R`, `B_w`, `B_z` of the drawn diagram.
* `TauCeti.trefoilTorusRegionEquiv`: `Fin 3` is the set of connected components of the complement
  of `α ∪ β`.
* `TauCeti.trefoilTorusRegionZeroHomeomorph`, `TauCeti.trefoilTorusRegionOneHomeomorph`,
  `TauCeti.trefoilTorusRegionTwoHomeomorph`: the regions are open rectangles.

## Main results

* `TauCeti.iUnion_trefoilTorusRegion`, `TauCeti.pairwise_disjoint_trefoilTorusRegion`: the regions
  partition the complement of `α ∪ β`.
* `TauCeti.connectedComponentIn_eq_trefoilTorusRegion`: the regions are the connected components of
  the complement of `α ∪ β`.
* `TauCeti.HeegaardRegionSystem.eventually_mem_trefoilTorusRegion_alphaLeft` and its three
  companions: the regions of `trefoil b` to either side of its arcs are those of the torus.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and knot invariants*, Adv. Math. **186** (2004),
  [arXiv:math/0209056](https://arxiv.org/abs/math/0209056), for doubly pointed diagrams and the
  trefoil.
* H. Goda, H. Matsuda and T. Morifuji, *Knot Floer homology of (1,1)-knots*, Geom. Dedicata
  **112** (2005), 197–214, for genus-one doubly pointed diagrams built from one vertical arc and
  rainbows.

The construction and the sequence of results follow those of the `S¹ × S²` analogue
`TauCeti.LowDimTopology.Heegaard.CircleTimesSphere.Torus.Region`.
-/

public section

noncomputable section

open Filter Function Set Topology

namespace TauCeti

open UnitAddTorus

/-! ### The lifted height of `β` -/

/-- The lifted height `H x = x - sin (2π x) / 4` of `β` is continuous. -/
private theorem continuous_add_circleTimesSphereHeight_neg_quarter :
    Continuous fun x : ℝ ↦ x + circleTimesSphereHeight (-1 / 4) x :=
  continuous_id.add ((circleTimesSphereHeight (-1 / 4)).continuous.comp continuous_quotient_mk')

/-- The lifted height of `β` increases by one over a period: `H (x + 1) = H x + 1`. -/
private theorem add_one_add_circleTimesSphereHeight_neg_quarter (x : ℝ) :
    x + 1 + circleTimesSphereHeight (-1 / 4) ((x + 1 : ℝ) : UnitAddCircle) =
      x + circleTimesSphereHeight (-1 / 4) x + 1 := by
  rw [AddCircle.coe_add_period]
  ring

/-- `H (x - 1) = H x - 1`. -/
private theorem sub_one_add_circleTimesSphereHeight_neg_quarter (x : ℝ) :
    x - 1 + circleTimesSphereHeight (-1 / 4) ((x - 1 : ℝ) : UnitAddCircle) =
      x + circleTimesSphereHeight (-1 / 4) x - 1 := by
  have h := add_one_add_circleTimesSphereHeight_neg_quarter (x - 1)
  rw [sub_add_cancel] at h
  linarith

/-- The lifted height of `β` is `0`, `0` and `1` at the parameters `0`, `1/4` and `3/4` of the
intersection points `x₂`, `x₀` and `x₁`. -/
private theorem add_circleTimesSphereHeight_neg_quarter_values :
    (0 : ℝ) + circleTimesSphereHeight (-1 / 4) ((0 : ℝ) : UnitAddCircle) = 0 ∧
      (1 / 4 : ℝ) + circleTimesSphereHeight (-1 / 4) ((1 / 4 : ℝ) : UnitAddCircle) = 0 ∧
      (3 / 4 : ℝ) + circleTimesSphereHeight (-1 / 4) ((3 / 4 : ℝ) : UnitAddCircle) = 1 :=
  ⟨by simp,
    by simpa using add_circleTimesSphereHeight_neg_quarter_trefoilCrossing 0,
    by simpa using add_circleTimesSphereHeight_neg_quarter_trefoilCrossing 1⟩

/-- Over `(-3/4, -1/4)` the lifted height of `β` lies in `(-1, 0)`: this is the vertical arc
translated by `(-1, -1)`. -/
private theorem add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_neg {x : ℝ}
    (hx : x ∈ Ioo (-3 / 4 : ℝ) (-1 / 4)) :
    x + circleTimesSphereHeight (-1 / 4) x ∈ Ioo (-1 : ℝ) 0 := by
  have h := add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_quarter_threeQuarters
    (t := x + 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [add_one_add_circleTimesSphereHeight_neg_quarter] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Over `(-1/4, 0)` the lifted height of `β` lies in `(0, 1/4)`: this is the rainbow above `α`
translated by `(-1, -1)`. -/
private theorem add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_neg_quarter {x : ℝ}
    (hx : x ∈ Ioo (-1 / 4 : ℝ) 0) :
    x + circleTimesSphereHeight (-1 / 4) x ∈ Ioo (0 : ℝ) (1 / 4) := by
  have h := add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_threeQuarters_one
    (t := x + 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [add_one_add_circleTimesSphereHeight_neg_quarter] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Over `(-3/4, 3/4)` the lifted height of `β` lies in `(-1, 1)`, so the band of the region `R`
has fibres of positive length there. -/
private theorem add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo {x : ℝ}
    (hx : x ∈ Ioo (-3 / 4 : ℝ) (3 / 4)) :
    x + circleTimesSphereHeight (-1 / 4) x ∈ Ioo (-1 : ℝ) 1 := by
  -- Walk through the arcs of `β` over `(-3/4, -1/4)`, `(-1/4, 0)`, `(0, 1/4)` and `(1/4, 3/4)`
  -- and the points between them, where the height is `0`.
  obtain ⟨hz₀, hz₁, hz₂⟩ := add_circleTimesSphereHeight_neg_quarter_values
  rcases lt_trichotomy x (-1 / 4) with h₁ | h₁ | h₁
  · have h := add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_neg ⟨hx.1, h₁⟩
    exact ⟨h.1, by linarith [h.2]⟩
  · have h := sub_one_add_circleTimesSphereHeight_neg_quarter (3 / 4)
    rw [hz₂, show (3 / 4 - 1 : ℝ) = x by linarith] at h
    rw [h]
    norm_num
  rcases lt_trichotomy x 0 with h₂ | rfl | h₂
  · have h := add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_neg_quarter ⟨h₁, h₂⟩
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · rw [hz₀]
    norm_num
  rcases lt_trichotomy x (1 / 4) with h₃ | rfl | h₃
  · have h := add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_zero_quarter ⟨h₂, h₃⟩
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · rw [hz₁]
    norm_num
  · have h :=
      add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_quarter_threeQuarters ⟨h₃, hx.2⟩
    exact ⟨by linarith [h.1], h.2⟩

/-- Over `(-3/4, 3/4)` the fibre `max (H x) 0 < y < 1 + min (H x) 0` of the band of `R` is a
nonempty interval. -/
private theorem max_lt_one_add_min_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (-3 / 4 : ℝ) (3 / 4)) :
    max (x + circleTimesSphereHeight (-1 / 4) x) 0 <
      1 + min (x + circleTimesSphereHeight (-1 / 4) x) 0 := by
  rw [← sub_lt_iff_lt_add, max_sub_min_eq_abs', sub_zero]
  exact abs_lt.2 (add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo hx)

/-! ### The regions -/

/-- The open bands of `ℝ²` whose images in the torus are the regions of the diagram of the
trefoil. -/
private def trefoilBand : Fin 3 → Set (ℝ × ℝ) :=
  ![regionBetween (fun x ↦ max (x + circleTimesSphereHeight (-1 / 4) x) 0)
      (fun x ↦ 1 + min (x + circleTimesSphereHeight (-1 / 4) x) 0) (Ioo (-3 / 4) (3 / 4)),
    regionBetween (fun _ ↦ 1) (fun x ↦ x + circleTimesSphereHeight (-1 / 4) x) (Ioo (3 / 4) 1),
    regionBetween (fun x ↦ x + circleTimesSphereHeight (-1 / 4) x) (fun _ ↦ 0) (Ioo 0 (1 / 4))]

/-- **The regions of the genus-one diagram of the trefoil on the torus.** With
`H x = x - sin (2π x) / 4` the lifted height of `β`, these are the images in the torus
`T² = ℝ² / ℤ²` of the open bands

* `max (H x) 0 < y < 1 + min (H x) 0` over `-3/4 < x < 3/4`, for `k = 0`: the disc `R`;
* `1 < y < H x` over `3/4 < x < 1`, for `k = 1`: the bigon `B_w` above `α`;
* `H x < y < 0` over `0 < x < 1/4`, for `k = 2`: the bigon `B_z` below `α`.

These are the connected components of the complement of the straight circle `α` of direction
`(1, 0)` and the curve `β` (`TauCeti.connectedComponentIn_eq_trefoilTorusRegion`). -/
def trefoilTorusRegion (k : Fin 3) : Set (UnitAddTorus (Fin 2)) :=
  ofProd '' trefoilBand k

/-- Membership in the band of the disc `R`. -/
private theorem mk_mem_trefoilBand_zero {u y : ℝ} :
    (u, y) ∈ trefoilBand 0 ↔ u ∈ Ioo (-3 / 4 : ℝ) (3 / 4) ∧
      max (u + circleTimesSphereHeight (-1 / 4) u) 0 < y ∧
        y < 1 + min (u + circleTimesSphereHeight (-1 / 4) u) 0 :=
  Iff.rfl

/-- Membership in the band of the bigon `B_w`. -/
private theorem mk_mem_trefoilBand_one {u y : ℝ} :
    (u, y) ∈ trefoilBand 1 ↔
      u ∈ Ioo (3 / 4 : ℝ) 1 ∧ 1 < y ∧ y < u + circleTimesSphereHeight (-1 / 4) u :=
  Iff.rfl

/-- Membership in the band of the bigon `B_z`. -/
private theorem mk_mem_trefoilBand_two {u y : ℝ} :
    (u, y) ∈ trefoilBand 2 ↔
      u ∈ Ioo (0 : ℝ) (1 / 4) ∧ u + circleTimesSphereHeight (-1 / 4) u < y ∧ y < 0 :=
  Iff.rfl

/-- A point lies in the disc `R₀` exactly when it has a lift `(u, y) ∈ ℝ²` with
`-3/4 < u < 3/4` and `max (H u) 0 < y < 1 + min (H u) 0`, where `H u = u - sin (2π u) / 4` is the
lifted height of `β`. -/
theorem mem_trefoilTorusRegion_zero_iff {x : UnitAddTorus (Fin 2)} :
    x ∈ trefoilTorusRegion 0 ↔
      ∃ u y : ℝ, ![(u : UnitAddCircle), (y : UnitAddCircle)] = x ∧
        u ∈ Ioo (-3 / 4 : ℝ) (3 / 4) ∧ max (u + circleTimesSphereHeight (-1 / 4) u) 0 < y ∧
          y < 1 + min (u + circleTimesSphereHeight (-1 / 4) u) 0 :=
  ⟨fun ⟨⟨u, y⟩, h, hx⟩ ↦ ⟨u, y, (ofProd_def _).symm.trans hx, h⟩,
    fun ⟨u, y, hx, h⟩ ↦ ⟨(u, y), h, (ofProd_def _).trans hx⟩⟩

/-- A point lies in the bigon `R₁` exactly when it has a lift `(u, y) ∈ ℝ²` with `3/4 < u < 1`
and `1 < y < H u`, where `H u = u - sin (2π u) / 4` is the lifted height of `β`. -/
theorem mem_trefoilTorusRegion_one_iff {x : UnitAddTorus (Fin 2)} :
    x ∈ trefoilTorusRegion 1 ↔
      ∃ u y : ℝ, ![(u : UnitAddCircle), (y : UnitAddCircle)] = x ∧ u ∈ Ioo (3 / 4 : ℝ) 1 ∧
        1 < y ∧ y < u + circleTimesSphereHeight (-1 / 4) u :=
  ⟨fun ⟨⟨u, y⟩, h, hx⟩ ↦ ⟨u, y, (ofProd_def _).symm.trans hx, h⟩,
    fun ⟨u, y, hx, h⟩ ↦ ⟨(u, y), h, (ofProd_def _).trans hx⟩⟩

/-- A point lies in the bigon `R₂` exactly when it has a lift `(u, y) ∈ ℝ²` with `0 < u < 1/4`
and `H u < y < 0`, where `H u = u - sin (2π u) / 4` is the lifted height of `β`. -/
theorem mem_trefoilTorusRegion_two_iff {x : UnitAddTorus (Fin 2)} :
    x ∈ trefoilTorusRegion 2 ↔
      ∃ u y : ℝ, ![(u : UnitAddCircle), (y : UnitAddCircle)] = x ∧ u ∈ Ioo (0 : ℝ) (1 / 4) ∧
        u + circleTimesSphereHeight (-1 / 4) u < y ∧ y < 0 :=
  ⟨fun ⟨⟨u, y⟩, h, hx⟩ ↦ ⟨u, y, (ofProd_def _).symm.trans hx, h⟩,
    fun ⟨u, y, hx, h⟩ ↦ ⟨(u, y), h, (ofProd_def _).trans hx⟩⟩

/-! ### Lifts to the plane -/

/-- The point `([u], [y])` lies on `β` exactly when `[y] = [H u]`. -/
private theorem ofProd_mem_range_trefoilBetaMap_iff {p : ℝ × ℝ} :
    ofProd p ∈ range trefoilBetaMap ↔
      (p.2 : UnitAddCircle) =
        ((p.1 + circleTimesSphereHeight (-1 / 4) p.1 : ℝ) : UnitAddCircle) := by
  refine ⟨fun ⟨θ, hθ⟩ ↦ ?_, fun h ↦ ⟨p.1, ?_⟩⟩
  · have h₀ : θ = p.1 := by simpa using congrFun hθ 0
    subst h₀
    have h₁ := congrFun hθ 1
    rw [trefoilBetaMap_apply_one, ofProd_apply_one] at h₁
    rw [← h₁, AddCircle.coe_add]
  · ext i
    fin_cases i
    · simp
    · simp [h]

/-- **The two constraints on a lift.** A lift `(u, y)` of a point of the region `R_k` has `y` in the
unit interval above `0`, `1`, `-1` for `k = 0, 1, 2`, and `y - H u` in the unit interval above `0`,
`-1`, `0`. -/
private theorem trefoilBand_bounds {k : Fin 3} {p : ℝ × ℝ} (hp : p ∈ trefoilBand k) :
    p.2 - ((![0, 1, -1] : Fin 3 → ℤ) k : ℝ) ∈ Ioo (0 : ℝ) 1 ∧
      p.2 - (p.1 + circleTimesSphereHeight (-1 / 4) p.1) - ((![0, -1, 0] : Fin 3 → ℤ) k : ℝ) ∈
        Ioo (0 : ℝ) 1 := by
  obtain ⟨u, y⟩ := p
  fin_cases k
  · obtain ⟨-, hp₀, hp₁⟩ := mk_mem_trefoilBand_zero.1 hp
    have h₁ := le_max_left (u + circleTimesSphereHeight (-1 / 4) u) 0
    have h₂ := le_max_right (u + circleTimesSphereHeight (-1 / 4) u) 0
    have h₃ := min_le_left (u + circleTimesSphereHeight (-1 / 4) u) 0
    have h₄ := min_le_right (u + circleTimesSphereHeight (-1 / 4) u) 0
    simp only [Fin.zero_eta, Matrix.cons_val_zero, Int.cast_zero, sub_zero]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · obtain ⟨hu, hp₀, hp₁⟩ := mk_mem_trefoilBand_one.1 hp
    have h := add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_threeQuarters_one hu
    simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_one,
      Int.cast_neg, sub_neg_eq_add]
    exact ⟨⟨by linarith, by linarith [h.2]⟩, ⟨by linarith [h.2], by linarith⟩⟩
  · obtain ⟨hu, hp₀, hp₁⟩ := mk_mem_trefoilBand_two.1 hp
    have h := add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_zero_quarter hu
    simp only [Fin.reduceFinMk, Matrix.cons_val, Int.cast_neg, Int.cast_one, sub_neg_eq_add,
      Int.cast_zero, sub_zero]
    exact ⟨⟨by linarith [h.1], by linarith⟩, ⟨by linarith, by linarith [h.1]⟩⟩

/-- **Two lifts of one point.** If `p` lifts a point of `R_j` and `q` lifts the same point of
`R_k`, then `q - p` is the integer vector `(e k - e j, f k - f j)` with `e = (0, 2, -1)` and
`f = (0, 1, -1)`: the two constraints of `trefoilBand_bounds` determine it. -/
private theorem trefoilBand_lift_eq {j k : Fin 3} {p q : ℝ × ℝ} (hp : p ∈ trefoilBand j)
    (hq : q ∈ trefoilBand k) (h : ofProd p = ofProd q) :
    q.1 = p.1 + (((![0, 2, -1] : Fin 3 → ℤ) k - (![0, 2, -1] : Fin 3 → ℤ) j : ℤ) : ℝ) ∧
      q.2 = p.2 + (((![0, 1, -1] : Fin 3 → ℤ) k - (![0, 1, -1] : Fin 3 → ℤ) j : ℤ) : ℝ) := by
  obtain ⟨h₀, h₁⟩ := ofProd_eq_ofProd_iff.1 h
  obtain ⟨m, hm⟩ := UnitAddCircle.coe_eq_coe_iff.1 h₀
  obtain ⟨n, hn⟩ := UnitAddCircle.coe_eq_coe_iff.1 h₁
  -- The two lifts see the same height of `β` over the circle.
  have hH : circleTimesSphereHeight (-1 / 4) q.1 = circleTimesSphereHeight (-1 / 4) p.1 :=
    congrArg _ h₀.symm
  obtain ⟨⟨hp₀, hp₁⟩, ⟨hp₂, hp₃⟩⟩ := trefoilBand_bounds hp
  obtain ⟨⟨hq₀, hq₁⟩, ⟨hq₂, hq₃⟩⟩ := trefoilBand_bounds hq
  rw [hH] at hq₂ hq₃
  set f := (![0, 1, -1] : Fin 3 → ℤ)
  set g := (![0, -1, 0] : Fin 3 → ℤ)
  -- An integer strictly between `-1` and `1` vanishes.
  have hint (z : ℤ) (h₁ : -1 < (z : ℝ)) (h₂ : (z : ℝ) < 1) : z = 0 := by
    have : -1 < z := by exact_mod_cast h₁
    have : z < 1 := by exact_mod_cast h₂
    omega
  have hn' : n + f k - f j = 0 := hint _ (by push_cast; linarith) (by push_cast; linarith)
  have hm' : n - m + g k - g j = 0 := hint _ (by push_cast; linarith) (by push_cast; linarith)
  have hmf : (m : ℝ) = f j - f k - g j + g k := by
    have : m = f j - f k - g j + g k := by omega
    exact_mod_cast this
  have hnf : (n : ℝ) = f j - f k := by
    have : n = f j - f k := by omega
    exact_mod_cast this
  have he : ∀ i, (![0, 2, -1] : Fin 3 → ℤ) i = f i - g i := by
    intro i
    fin_cases i <;> rfl
  rw [he k, he j]
  push_cast
  constructor <;> linarith

/-- The first coordinate of a lift of a point of `R_k` lies in `(-3/4, 3/4)`, `(3/4, 1)` or
`(0, 1/4)` for `k = 0, 1, 2`. -/
private theorem trefoilBand_fst_mem {k : Fin 3} {p : ℝ × ℝ} (hp : p ∈ trefoilBand k) :
    p.1 ∈ Ioo ((![-3 / 4, 3 / 4, 0] : Fin 3 → ℝ) k) ((![3 / 4, 1, 1 / 4] : Fin 3 → ℝ) k) := by
  fin_cases k <;> exact hp.1

/-- A point `(u, y)` with `-3/4 < u < 3/4` lies in the band of `R` when `y` lies above `0` and
`H u`, and below `1` and `1 + H u`. -/
private theorem mk_mem_trefoilBand_zero_of_lt {u y : ℝ} (hu : u ∈ Ioo (-3 / 4 : ℝ) (3 / 4))
    (h₀ : 0 < y) (h₁ : u + circleTimesSphereHeight (-1 / 4) u < y) (h₂ : y < 1)
    (h₃ : y < 1 + (u + circleTimesSphereHeight (-1 / 4) u)) : (u, y) ∈ trefoilBand 0 := by
  refine mk_mem_trefoilBand_zero.2 ⟨hu, max_lt h₁ h₀, ?_⟩
  rw [← min_add_add_left, add_zero]
  exact lt_min h₃ h₂

/-! ### The regions partition the complement of `α ∪ β` -/

/-- The bands of the regions are open. -/
private theorem isOpen_trefoilBand (k : Fin 3) : IsOpen (trefoilBand k) := by
  have hH := continuous_add_circleTimesSphereHeight_neg_quarter
  fin_cases k
  · exact isOpen_regionBetween isOpen_Ioo (hH.max continuous_const).continuousOn
      (continuous_const.add (hH.min continuous_const)).continuousOn
  · exact isOpen_regionBetween isOpen_Ioo continuousOn_const hH.continuousOn
  · exact isOpen_regionBetween isOpen_Ioo hH.continuousOn continuousOn_const

/-- Each region `R₀`, `R₁`, `R₂` is open in the torus. -/
theorem isOpen_trefoilTorusRegion (k : Fin 3) : IsOpen (trefoilTorusRegion k) :=
  -- Each region is the image of an open band under the open map `ℝ² → T²`.
  isOpenMap_ofProd _ (isOpen_trefoilBand k)

/-- **The regions are connected.** Each region `R₀`, `R₁`, `R₂` is connected. -/
theorem isConnected_trefoilTorusRegion (k : Fin 3) : IsConnected (trefoilTorusRegion k) := by
  -- Each region is the image of a band between two strictly ordered continuous graphs over an
  -- interval.
  have hH := continuous_add_circleTimesSphereHeight_neg_quarter
  refine IsConnected.image ?_ _ continuous_ofProd.continuousOn
  fin_cases k
  · exact isConnected_regionBetween (isConnected_Ioo (by norm_num))
      (φ' := fun x : ℝ ↦ 1 + min (x + circleTimesSphereHeight (-1 / 4) x) 0)
      (hH.max continuous_const).continuousOn
      (continuous_const.add (hH.min continuous_const)).continuousOn
      fun _ ↦ max_lt_one_add_min_of_mem_Ioo
  · exact isConnected_regionBetween (isConnected_Ioo (by norm_num)) continuousOn_const
      hH.continuousOn fun x hx ↦
        (add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_threeQuarters_one hx).1
  · exact isConnected_regionBetween (isConnected_Ioo (by norm_num)) hH.continuousOn
      continuousOn_const fun x hx ↦
        (add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_zero_quarter hx).2

/-- **The regions are pairwise disjoint.** -/
theorem pairwise_disjoint_trefoilTorusRegion : Pairwise (Disjoint on trefoilTorusRegion) := by
  -- Two lifts of a common point in different bands differ by an integer vector whose first
  -- coordinate `e k - e j` is incompatible with the intervals of the two bands.
  intro j k hjk
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hpq⟩
  have h := (trefoilBand_lift_eq hp hq hpq.symm).1
  have hp₁ := trefoilBand_fst_mem hp
  have hq₁ := trefoilBand_fst_mem hq
  fin_cases j <;> fin_cases k
  all_goals first
    | exact absurd rfl hjk
    | norm_num at h hp₁ hq₁
      linarith [hp₁.1, hp₁.2, hq₁.1, hq₁.2]

/-- **The regions avoid `α` and `β`.** A lift `(u, y)` of a point of a region has `y ∉ ℤ` and
`y - H u ∉ ℤ`. -/
private theorem trefoilTorusRegion_subset_compl (k : Fin 3) :
    trefoilTorusRegion k ⊆
      (range (straightCircleHom UnitAddCircle ![1, 0]) ∪ range trefoilBetaMap)ᶜ := by
  rintro _ ⟨⟨u, y⟩, hp, rfl⟩
  simp only [mem_compl_iff, mem_union, ← AddMonoidHom.coe_range, SetLike.mem_coe,
    mem_straightCircle_one_zero_iff, ofProd_apply_one, ofProd_mem_range_trefoilBetaMap_iff, not_or]
  obtain ⟨⟨h₀, h₁⟩, ⟨h₂, h₃⟩⟩ := trefoilBand_bounds hp
  dsimp only at h₀ h₁ h₂ h₃
  set m := (![0, 1, -1] : Fin 3 → ℤ) k
  set n := (![0, -1, 0] : Fin 3 → ℤ) k
  -- `y` lies strictly between `m` and `m + 1`, and strictly between `H u + n` and `H u + n + 1`.
  refine ⟨fun h ↦ AddCircle.coe_ne_coe_of_lt_of_lt_add (p := (1 : ℝ)) (a := (m : ℝ)) (b := y)
      (by linarith) (by linarith) ?_, fun h ↦ AddCircle.coe_ne_coe_of_lt_of_lt_add (p := (1 : ℝ))
      (a := u + circleTimesSphereHeight (-1 / 4) u + n) (b := y) (by linarith) (by linarith) ?_⟩
  · rw [h]
    exact UnitAddCircle.coe_eq_zero_iff.2 ⟨m, rfl⟩
  · rw [h, AddCircle.coe_add_intCast]

/-- A point `([u], [y])` with `0 ≤ u < 1` and `0 < y < 1`, off every lift `y = H u + n` of `β`,
lies in one of the regions: place `(u, y)` according to the arc of `β` over `u`. -/
private theorem exists_ofProd_mem_trefoilTorusRegion {u y : ℝ} (hu : u ∈ Ico (0 : ℝ) 1)
    (hy₀ : 0 < y) (hy : y < 1)
    (hne : ∀ n : ℤ, y ≠ u + circleTimesSphereHeight (-1 / 4) u + n) :
    ∃ k, ofProd (u, y) ∈ trefoilTorusRegion k := by
  obtain ⟨hz₀, hz₁, hz₂⟩ := add_circleTimesSphereHeight_neg_quarter_values
  have hsub := sub_one_add_circleTimesSphereHeight_neg_quarter u
  -- The lift `(u - 1, y)` represents the same point.
  have hlift : ofProd (u - 1, y) = ofProd (u, y) := by
    rw [← ofProd_mk_add_one_left, sub_add_cancel]
  rcases hu.1.eq_or_lt with rfl | h₁
  · -- Over `x₂`: the disc `R`.
    exact ⟨0, _, mk_mem_trefoilBand_zero_of_lt (by norm_num) hy₀ (by rw [hz₀]; exact hy₀) hy
      (by rw [hz₀]; linarith [hy]), rfl⟩
  rcases lt_trichotomy u (1 / 4) with h₂ | rfl | h₂
  · -- Over the rainbow below `α`: `R` below the lift `H u + 1` of `β`, `B_z` above it.
    have hH := add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_zero_quarter ⟨h₁, h₂⟩
    rcases (hne 1).lt_or_gt with hlt | hgt
    · push_cast at hlt
      exact ⟨0, _, mk_mem_trefoilBand_zero_of_lt ⟨by linarith, by linarith⟩ hy₀
        (by linarith [hH.2]) hy (by linarith), rfl⟩
    · push_cast at hgt
      refine ⟨2, (u, y - 1), mk_mem_trefoilBand_two.2 ⟨⟨h₁, h₂⟩, by linarith, by linarith [hy]⟩,
        ?_⟩
      rw [← ofProd_mk_add_one_right, sub_add_cancel]
  · -- Over `x₀`: the disc `R`.
    exact ⟨0, _, mk_mem_trefoilBand_zero_of_lt (by norm_num) hy₀ (by rw [hz₁]; exact hy₀) hy
      (by rw [hz₁]; linarith [hy]), rfl⟩
  rcases lt_trichotomy u (3 / 4) with h₃ | rfl | h₃
  · -- Over the vertical arc: `R` on both sides of `β`, through `(u, y)` above it and through
    -- `(u - 1, y)` below it.
    have hH :=
      add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_quarter_threeQuarters ⟨h₂, h₃⟩
    rcases (hne 0).lt_or_gt with hlt | hgt
    · rw [Int.cast_zero, add_zero] at hlt
      refine ⟨0, _, mk_mem_trefoilBand_zero_of_lt ⟨by linarith, by linarith⟩ hy₀ ?_ hy ?_,
        hlift⟩ <;> rw [hsub] <;> linarith [hH.1, hH.2]
    · rw [Int.cast_zero, add_zero] at hgt
      exact ⟨0, _, mk_mem_trefoilBand_zero_of_lt ⟨by linarith, h₃⟩ hy₀ hgt hy
        (by linarith [hH.1, hy]), rfl⟩
  · -- Over `x₁`: the disc `R`, through the lift `(-1/4, y)`.
    refine ⟨0, _, mk_mem_trefoilBand_zero_of_lt (by norm_num) hy₀ ?_ hy ?_, hlift⟩ <;>
      rw [hsub, hz₂] <;> linarith [hy]
  · -- Over the rainbow above `α`: `B_w` below the lift `H u - 1` of `β`, `R` above it.
    have hH := add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_threeQuarters_one
      ⟨h₃, hu.2⟩
    rcases (hne (-1)).lt_or_gt with hlt | hgt
    · push_cast at hlt
      exact ⟨1, (u, y + 1), mk_mem_trefoilBand_one.2 ⟨⟨h₃, hu.2⟩, by linarith, by linarith⟩,
        ofProd_mk_add_one_right u y⟩
    · push_cast at hgt
      refine ⟨0, _, mk_mem_trefoilBand_zero_of_lt ⟨by linarith, by linarith [hu.2]⟩ hy₀ ?_ hy
        ?_, hlift⟩ <;> rw [hsub] <;> linarith [hH.1, hy]

/-- **The regions cover the complement of `α ∪ β`.** The union of the three regions is the
complement of the union of the straight circle `α` of direction `(1, 0)` and the curve `β`. -/
theorem iUnion_trefoilTorusRegion :
    ⋃ k, trefoilTorusRegion k =
      (range (straightCircleHom UnitAddCircle ![1, 0]) ∪ range trefoilBetaMap)ᶜ := by
  refine (iUnion_subset trefoilTorusRegion_subset_compl).antisymm fun x hx ↦ ?_
  -- Lift `x` to `(u, y)` with `0 ≤ u < 1` and `0 ≤ y < 1`. Off `α`, `y ≠ 0`; off `β`, `y` differs
  -- from the heights `H u + n` of the lifts of `β` over `u`.
  obtain ⟨⟨u, y⟩, ⟨hu, hy⟩, rfl⟩ := surjOn_ofProd_Ico_prod_Ico (mem_univ x)
  dsimp only at hu hy
  simp only [mem_compl_iff, mem_union, ← AddMonoidHom.coe_range, SetLike.mem_coe,
    mem_straightCircle_one_zero_iff, ofProd_apply_one, ofProd_mem_range_trefoilBetaMap_iff,
    not_or] at hx
  obtain ⟨hα, hβ⟩ := hx
  have hy₀ : 0 < y := hy.1.lt_of_ne fun h ↦ hα (by rw [← h, AddCircle.coe_zero])
  exact mem_iUnion.2 (exists_ofProd_mem_trefoilTorusRegion hu hy₀ hy.2 fun n h ↦
    hβ (by rw [h, AddCircle.coe_add_intCast]))

/-- **The regions are the connected components of the complement of `α ∪ β`.** For `x` in the
region `R_k`, the connected component of `x` in the complement of the straight circle `α` of
direction `(1, 0)` and the curve `β` is `R_k`. -/
theorem connectedComponentIn_eq_trefoilTorusRegion {k : Fin 3} {x : UnitAddTorus (Fin 2)}
    (hx : x ∈ trefoilTorusRegion k) :
    connectedComponentIn
        (range (straightCircleHom UnitAddCircle ![1, 0]) ∪ range trefoilBetaMap)ᶜ x =
      trefoilTorusRegion k := by
  rw [← iUnion_trefoilTorusRegion]
  exact (isConnected_trefoilTorusRegion k).isPreconnected.connectedComponentIn_iUnion_eq
    isOpen_trefoilTorusRegion pairwise_disjoint_trefoilTorusRegion hx

/-- **The regions are the connected components.** `k ↦ R_k` is a bijection from `Fin 3` onto the
connected components of the complement of the straight circle `α` of direction `(1, 0)` and the
curve `β`: the component of `k` has the carrier `R_k`
(`TauCeti.carrierIn_trefoilTorusRegionEquiv`), and the component of a point of `R_k` is that of `k`
(`TauCeti.trefoilTorusRegionEquiv_symm_mk`). -/
def trefoilTorusRegionEquiv :
    Fin 3 ≃ ConnectedComponents
      ↥(range (straightCircleHom UnitAddCircle ![1, 0]) ∪ range trefoilBetaMap)ᶜ :=
  (ConnectedComponents.equivOfIsOpenOfIsConnected isOpen_trefoilTorusRegion
    pairwise_disjoint_trefoilTorusRegion iUnion_trefoilTorusRegion
    isConnected_trefoilTorusRegion).symm

/-- The connected component of the complement of `α ∪ β` corresponding to `k : Fin 3` is the
region `R_k`. -/
@[simp]
theorem carrierIn_trefoilTorusRegionEquiv (k : Fin 3) :
    (trefoilTorusRegionEquiv k).carrierIn = trefoilTorusRegion k :=
  ConnectedComponents.carrierIn_equivOfIsOpenOfIsConnected_symm_apply _ _ _ _ k

/-- A point of the region `R_k` lies in the connected component of the complement of `α ∪ β`
corresponding to `k : Fin 3`. -/
theorem trefoilTorusRegionEquiv_symm_mk {k : Fin 3}
    (x : ↥(range (straightCircleHom UnitAddCircle ![1, 0]) ∪ range trefoilBetaMap)ᶜ)
    (hx : (x : UnitAddTorus (Fin 2)) ∈ trefoilTorusRegion k) :
    trefoilTorusRegionEquiv.symm (.mk x) = k :=
  ConnectedComponents.equivOfIsOpenOfIsConnected_mk _ _ _ _ x hx

/-! ### The regions are three discs -/

/-- The map `(u, y) ↦ ([u], [y])` is injective on each band: two lifts of one point of `R_k`
differ by the integer vector `(e k - e k, f k - f k) = 0` of `trefoilBand_lift_eq`. -/
private theorem injOn_ofProd_trefoilBand (k : Fin 3) : InjOn ofProd (trefoilBand k) := by
  intro p hp q hq h
  obtain ⟨h₁, h₂⟩ := trefoilBand_lift_eq hp hq h
  simp only [sub_self, Int.cast_zero, add_zero] at h₁ h₂
  exact Prod.ext h₁.symm h₂.symm

/-- The band of `R_k` is homeomorphic to `R_k`, which is its image by definition. -/
private def trefoilBandHomeomorph (k : Fin 3) : trefoilBand k ≃ₜ trefoilTorusRegion k :=
  isOpenMap_ofProd.homeomorphImage continuous_ofProd.continuousOn (isOpen_trefoilBand k)
    (injOn_ofProd_trefoilBand k)

/-- The band of `R₀`. -/
private theorem trefoilBand_zero : trefoilBand 0 =
    regionBetween (fun x : ℝ ↦ max (x + circleTimesSphereHeight (-1 / 4) x) 0)
      (fun x ↦ 1 + min (x + circleTimesSphereHeight (-1 / 4) x) 0) (Ioo (-3 / 4) (3 / 4)) :=
  rfl

/-- The band of `R₁`. -/
private theorem trefoilBand_one : trefoilBand 1 =
    regionBetween (fun _ ↦ 1) (fun x : ℝ ↦ x + circleTimesSphereHeight (-1 / 4) x)
      (Ioo (3 / 4) 1) :=
  rfl

/-- The band of `R₂`. -/
private theorem trefoilBand_two : trefoilBand 2 =
    regionBetween (fun x : ℝ ↦ x + circleTimesSphereHeight (-1 / 4) x) (fun _ ↦ 0)
      (Ioo 0 (1 / 4)) :=
  rfl

/-- The homeomorphism `trefoilBandHomeomorph k` is `(u, y) ↦ ([u], [y])`. -/
private theorem coe_trefoilBandHomeomorph_apply (k : Fin 3) (p : trefoilBand k) :
    (trefoilBandHomeomorph k p : UnitAddTorus (Fin 2)) = ofProd p :=
  IsOpenMap.coe_homeomorphImage_apply _ _ _ _ p

/-- **The region `R` is a disc.** The region `R₀` is homeomorphic to the open rectangle
`(-3/4, 3/4) × (0, 1)`. The inverse sends `(u, t)` to the point `([u], [y])` at relative height `t`
in the fibre `max (H u) 0 < y < 1 + min (H u) 0`, with `H` the lifted height of `β`
(`TauCeti.coe_trefoilTorusRegionZeroHomeomorph_symm_apply`). -/
def trefoilTorusRegionZeroHomeomorph :
    trefoilTorusRegion 0 ≃ₜ Ioo (-3 / 4 : ℝ) (3 / 4) ×ˢ Ioo (0 : ℝ) 1 :=
  have hH := continuous_add_circleTimesSphereHeight_neg_quarter
  (trefoilBandHomeomorph 0).symm.trans <| (Homeomorph.setCongr trefoilBand_zero).trans <|
    regionBetweenHomeomorph
    (φ := fun x : ℝ ↦ max (x + circleTimesSphereHeight (-1 / 4) x) 0)
    (φ' := fun x : ℝ ↦ 1 + min (x + circleTimesSphereHeight (-1 / 4) x) 0)
    (hH.max continuous_const).continuousOn
    (continuous_const.add (hH.min continuous_const)).continuousOn
    fun _ ↦ max_lt_one_add_min_of_mem_Ioo

/-- The inverse of the homeomorphism of `R₀` with `(-3/4, 3/4) × (0, 1)` sends `(u, t)` to the
point at relative height `t` between `max (H u) 0` and `1 + min (H u) 0`, where `H` is the lifted
height of `β`. -/
@[simp]
theorem coe_trefoilTorusRegionZeroHomeomorph_symm_apply
    (q : Ioo (-3 / 4 : ℝ) (3 / 4) ×ˢ Ioo (0 : ℝ) 1) :
    (trefoilTorusRegionZeroHomeomorph.symm q : UnitAddTorus (Fin 2)) =
      ofProd ((q : ℝ × ℝ).1,
        max ((q : ℝ × ℝ).1 + circleTimesSphereHeight (-1 / 4) (q : ℝ × ℝ).1) 0 +
          (q : ℝ × ℝ).2 *
            (1 + min ((q : ℝ × ℝ).1 + circleTimesSphereHeight (-1 / 4) (q : ℝ × ℝ).1) 0 -
              max ((q : ℝ × ℝ).1 + circleTimesSphereHeight (-1 / 4) (q : ℝ × ℝ).1) 0)) := by
  simp only [trefoilTorusRegionZeroHomeomorph, Homeomorph.symm_trans_apply, Homeomorph.symm_symm,
    Homeomorph.setCongr_symm_apply, coe_trefoilBandHomeomorph_apply,
    coe_regionBetweenHomeomorph_symm_apply]

/-- **The bigon `B_w` is a disc.** The region `R₁` is homeomorphic to the open rectangle
`(3/4, 1) × (0, 1)`. The inverse sends `(u, t)` to `([u], [1 + t (H u - 1)])`, with `H` the lifted
height of `β` (`TauCeti.coe_trefoilTorusRegionOneHomeomorph_symm_apply`). -/
def trefoilTorusRegionOneHomeomorph : trefoilTorusRegion 1 ≃ₜ Ioo (3 / 4 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 :=
  (trefoilBandHomeomorph 1).symm.trans <| (Homeomorph.setCongr trefoilBand_one).trans <|
    regionBetweenHomeomorph (φ := fun _ ↦ 1)
    (φ' := fun x : ℝ ↦ x + circleTimesSphereHeight (-1 / 4) x) continuousOn_const
    continuous_add_circleTimesSphereHeight_neg_quarter.continuousOn fun _ hx ↦
      (add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_threeQuarters_one hx).1

/-- The inverse of the homeomorphism of `R₁` with `(3/4, 1) × (0, 1)` sends `(u, t)` to
`([u], [1 + t (H u - 1)])`, where `H` is the lifted height of `β`. -/
@[simp]
theorem coe_trefoilTorusRegionOneHomeomorph_symm_apply (q : Ioo (3 / 4 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    (trefoilTorusRegionOneHomeomorph.symm q : UnitAddTorus (Fin 2)) =
      ofProd ((q : ℝ × ℝ).1, 1 + (q : ℝ × ℝ).2 *
        ((q : ℝ × ℝ).1 + circleTimesSphereHeight (-1 / 4) (q : ℝ × ℝ).1 - 1)) := by
  simp only [trefoilTorusRegionOneHomeomorph, Homeomorph.symm_trans_apply, Homeomorph.symm_symm,
    Homeomorph.setCongr_symm_apply, coe_trefoilBandHomeomorph_apply,
    coe_regionBetweenHomeomorph_symm_apply]

/-- **The bigon `B_z` is a disc.** The region `R₂` is homeomorphic to the open rectangle
`(0, 1/4) × (0, 1)`. The inverse sends `(u, t)` to `([u], [H u - t H u])`, with `H` the lifted
height of `β` (`TauCeti.coe_trefoilTorusRegionTwoHomeomorph_symm_apply`). -/
def trefoilTorusRegionTwoHomeomorph :
    trefoilTorusRegion 2 ≃ₜ Ioo (0 : ℝ) (1 / 4) ×ˢ Ioo (0 : ℝ) 1 :=
  (trefoilBandHomeomorph 2).symm.trans <| (Homeomorph.setCongr trefoilBand_two).trans <|
    regionBetweenHomeomorph
    (φ := fun x : ℝ ↦ x + circleTimesSphereHeight (-1 / 4) x) (φ' := fun _ ↦ 0)
    continuous_add_circleTimesSphereHeight_neg_quarter.continuousOn continuousOn_const
    fun _ hx ↦ (add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_zero_quarter hx).2

/-- The inverse of the homeomorphism of `R₂` with `(0, 1/4) × (0, 1)` sends `(u, t)` to
`([u], [H u - t H u])`, where `H` is the lifted height of `β`. -/
@[simp]
theorem coe_trefoilTorusRegionTwoHomeomorph_symm_apply (q : Ioo (0 : ℝ) (1 / 4) ×ˢ Ioo (0 : ℝ) 1) :
    (trefoilTorusRegionTwoHomeomorph.symm q : UnitAddTorus (Fin 2)) =
      ofProd ((q : ℝ × ℝ).1, (q : ℝ × ℝ).1 + circleTimesSphereHeight (-1 / 4) (q : ℝ × ℝ).1 -
        (q : ℝ × ℝ).2 * ((q : ℝ × ℝ).1 + circleTimesSphereHeight (-1 / 4) (q : ℝ × ℝ).1)) := by
  simp only [trefoilTorusRegionTwoHomeomorph, Homeomorph.symm_trans_apply, Homeomorph.symm_symm,
    Homeomorph.setCongr_symm_apply, coe_trefoilBandHomeomorph_apply,
    coe_regionBetweenHomeomorph_symm_apply]
  congr 2
  ring

/-! ### The regions to either side of the arcs -/

/-- The point `x_a + (s, δ)` of the torus is `([c_a + s], [δ])`, with `c_a` the parameter of
`x_a`. -/
private theorem trefoilTorusPoint_add_eq (a : Fin 3) (s δ : ℝ) :
    trefoilTorusPoint a + ![(s : UnitAddCircle), (δ : UnitAddCircle)] =
      ofProd (trefoilCrossing a + s, δ) := by
  ext i
  fin_cases i <;> simp

/-- The point of `β` over `u` moved by `(0, δ)` is `([u], [H u + δ])`. -/
private theorem trefoilBetaMap_add_eq (u δ : ℝ) :
    trefoilBetaMap (u : UnitAddCircle) + ![(0 : UnitAddCircle), (δ : UnitAddCircle)] =
      ofProd (u, u + circleTimesSphereHeight (-1 / 4) u + δ) := by
  ext i
  fin_cases i <;> simp [add_assoc]

namespace HeegaardRegionSystem

variable {B : Type*} (b : B → Fin 3)

/-- **The regions above the arcs of `α`.** The points pushed off the arc of `α` from `x_a` to
`x_{a + 1}`, `0 < s < ℓ_a`, by a small `δ > 0` in its left normal direction `(0, 1)` lie in the
region `R_k` of the torus for the region `k = alphaLeft a` of `trefoil b`. -/
theorem eventually_mem_trefoilTorusRegion_alphaLeft (a : Fin 3) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) (trefoilArcLength a)) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0,
      trefoilTorusPoint a + ![(s : UnitAddCircle), (δ : UnitAddCircle)] ∈
        trefoilTorusRegion ((trefoil b).alphaLeft a) := by
  simp_rw [trefoilTorusPoint_add_eq, trefoil_alphaLeft]
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
  · -- Below the vertical arc of `β`: the disc `R`, through the lift `(1/4 + s - 1, δ)`.
    simp only [trefoilArcLength_zero, trefoilCrossing_zero] at hs ⊢
    have hu : 1 / 4 + s ∈ Ioo (1 / 4 : ℝ) (3 / 4) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hH := add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_quarter_threeQuarters hu
    have hsub := sub_one_add_circleTimesSphereHeight_neg_quarter (1 / 4 + s)
    filter_upwards [Ioo_mem_nhdsGT hH.1] with δ hδ
    refine ⟨(1 / 4 + s - 1, δ), mk_mem_trefoilBand_zero_of_lt
      ⟨by linarith [hs.1], by linarith [hs.2]⟩ hδ.1 ?_ (by linarith [hδ.2, hH.2]) ?_,
      by rw [← ofProd_mk_add_one_left, sub_add_cancel]⟩ <;>
      rw [hsub] <;> linarith [hδ.1, hδ.2, hH.2]
  · -- Under the rainbow above `α`: the bigon `B_w`, through the lift `(3/4 + s, δ + 1)`.
    simp only [trefoilArcLength_one, trefoilCrossing_one] at hs ⊢
    have hu : 3 / 4 + s ∈ Ioo (3 / 4 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hH := add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_threeQuarters_one hu
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hH.1)] with δ hδ
    exact ⟨_, mk_mem_trefoilBand_one.2 ⟨hu, by linarith [hδ.1], by linarith [hδ.2]⟩,
      ofProd_mk_add_one_right _ _⟩
  · -- Above the rainbow below `α`: the disc `R`.
    simp only [trefoilArcLength_two, trefoilCrossing_two, zero_add] at hs ⊢
    have hH := add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_zero_quarter hs
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with δ hδ
    exact ⟨_, mk_mem_trefoilBand_zero_of_lt ⟨by linarith [hs.1], by linarith [hs.2]⟩ hδ.1
      (by linarith [hH.2, hδ.1]) (by linarith [hδ.2]) (by linarith [hH.1, hδ.2]), rfl⟩

/-- **The regions below the arcs of `α`.** The points of the arc of `α` from `x_a` to `x_{a + 1}`,
`0 < s < ℓ_a`, moved by `(0, δ)` for a small `δ < 0`, that is, pushed off in its right normal
direction `(0, -1)`, lie in the region `R_k` of the torus for the region `k = alphaRight a` of
`trefoil b`. -/
theorem eventually_mem_trefoilTorusRegion_alphaRight (a : Fin 3) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) (trefoilArcLength a)) :
    ∀ᶠ δ : ℝ in 𝓝[<] 0,
      trefoilTorusPoint a + ![(s : UnitAddCircle), (δ : UnitAddCircle)] ∈
        trefoilTorusRegion ((trefoil b).alphaRight a) := by
  simp_rw [trefoilTorusPoint_add_eq, trefoil_alphaRight]
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
  · -- Above the vertical arc of `β`: the disc `R`, through the lift `(1/4 + s, δ + 1)`.
    simp only [trefoilArcLength_zero, trefoilCrossing_zero] at hs ⊢
    have hu : 1 / 4 + s ∈ Ioo (1 / 4 : ℝ) (3 / 4) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hH := add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_quarter_threeQuarters hu
    filter_upwards [Ioo_mem_nhdsLT (sub_neg.2 hH.2)] with δ hδ
    exact ⟨_, mk_mem_trefoilBand_zero_of_lt ⟨by linarith [hu.1], hu.2⟩ (by linarith [hδ.1, hH.1])
      (by linarith [hδ.1]) (by linarith [hδ.2]) (by linarith [hδ.2, hH.1]),
      ofProd_mk_add_one_right _ _⟩
  · -- Above the rainbow above `α`, seen from below: the disc `R`, through the lift
    -- `(3/4 + s - 1, δ + 1)`.
    simp only [trefoilArcLength_one, trefoilCrossing_one] at hs ⊢
    have hu : 3 / 4 + s ∈ Ioo (3 / 4 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hH := add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_threeQuarters_one hu
    have hsub := sub_one_add_circleTimesSphereHeight_neg_quarter (3 / 4 + s)
    filter_upwards [Ioo_mem_nhdsLT (show (-1 / 2 : ℝ) < 0 by norm_num)] with δ hδ
    refine ⟨(3 / 4 + s - 1, δ + 1), mk_mem_trefoilBand_zero_of_lt
      ⟨by linarith [hs.1], by linarith [hs.2]⟩ (by linarith [hδ.1]) ?_ (by linarith [hδ.2]) ?_,
      ?_⟩
    · rw [hsub]
      linarith [hδ.1, hH.2]
    · rw [hsub]
      linarith [hδ.2, hH.1]
    · rw [← ofProd_mk_add_one_left, sub_add_cancel, ofProd_mk_add_one_right]
  · -- Under `α`, inside the rainbow below it: the bigon `B_z`.
    simp only [trefoilArcLength_two, trefoilCrossing_two, zero_add] at hs ⊢
    have hH := add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_zero_quarter hs
    filter_upwards [Ioo_mem_nhdsLT hH.2] with δ hδ
    exact ⟨_, mk_mem_trefoilBand_two.2 ⟨hs, hδ.1, hδ.2⟩, rfl⟩

/-- **The regions above the arcs of `β`.** The points pushed off the arc of `β` from `x_a` to
`x_{a + 1}`, over the parameters `c_a + s` with `0 < s < ℓ_a`, by a small `δ > 0` in the direction
`(0, 1)`, which points to the left of `β`, lie in the region `R_k` of the torus for the region
`k = betaLeft a` of `trefoil b`. -/
theorem eventually_mem_trefoilTorusRegion_betaLeft (a : Fin 3) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) (trefoilArcLength a)) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0,
      trefoilBetaMap ((trefoilCrossing a + s : ℝ) : UnitAddCircle) +
          ![(0 : UnitAddCircle), (δ : UnitAddCircle)] ∈
        trefoilTorusRegion ((trefoil b).betaLeft a) := by
  simp_rw [trefoilBetaMap_add_eq, trefoil_betaLeft]
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
  · -- Above the vertical arc: the disc `R`.
    simp only [trefoilArcLength_zero, trefoilCrossing_zero] at hs ⊢
    have hu : 1 / 4 + s ∈ Ioo (1 / 4 : ℝ) (3 / 4) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hH := add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_quarter_threeQuarters hu
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hH.2)] with δ hδ
    exact ⟨_, mk_mem_trefoilBand_zero_of_lt ⟨by linarith [hu.1], hu.2⟩ (by linarith [hδ.1, hH.1])
      (by linarith [hδ.1]) (by linarith [hδ.2]) (by linarith [hδ.2, hH.1]), rfl⟩
  · -- Above the rainbow above `α`: the disc `R`, through the lift `(3/4 + s - 1, H + δ - 1)`.
    simp only [trefoilArcLength_one, trefoilCrossing_one] at hs ⊢
    have hu : 3 / 4 + s ∈ Ioo (3 / 4 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hH := add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_threeQuarters_one hu
    have hsub := sub_one_add_circleTimesSphereHeight_neg_quarter (3 / 4 + s)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with δ hδ
    refine ⟨(3 / 4 + s - 1, 3 / 4 + s + circleTimesSphereHeight (-1 / 4) (3 / 4 + s : ℝ) + δ - 1),
      mk_mem_trefoilBand_zero_of_lt ⟨by linarith [hs.1], by linarith [hs.2]⟩
        (by linarith [hδ.1, hH.1]) ?_ (by linarith [hδ.2, hH.2]) ?_, ?_⟩
    · rw [hsub]
      linarith [hδ.1]
    · rw [hsub]
      linarith [hδ.2, hH.2]
    · rw [← ofProd_mk_add_one_left, sub_add_cancel, ← ofProd_mk_add_one_right, sub_add_cancel]
  · -- Inside the rainbow below `α`: the bigon `B_z`.
    simp only [trefoilArcLength_two, trefoilCrossing_two, zero_add] at hs ⊢
    have hH := add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_zero_quarter hs
    filter_upwards [Ioo_mem_nhdsGT (neg_pos.2 hH.2)] with δ hδ
    exact ⟨_, mk_mem_trefoilBand_two.2 ⟨hs, by linarith [hδ.1], by linarith [hδ.2]⟩, rfl⟩

/-- **The regions below the arcs of `β`.** The points of the arc of `β` from `x_a` to `x_{a + 1}`,
over the parameters `c_a + s` with `0 < s < ℓ_a`, moved by `(0, δ)` for a small `δ < 0`, that is,
pushed off to the right of `β`, lie in the region `R_k` of the torus for the region
`k = betaRight a` of `trefoil b`. -/
theorem eventually_mem_trefoilTorusRegion_betaRight (a : Fin 3) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) (trefoilArcLength a)) :
    ∀ᶠ δ : ℝ in 𝓝[<] 0,
      trefoilBetaMap ((trefoilCrossing a + s : ℝ) : UnitAddCircle) +
          ![(0 : UnitAddCircle), (δ : UnitAddCircle)] ∈
        trefoilTorusRegion ((trefoil b).betaRight a) := by
  simp_rw [trefoilBetaMap_add_eq, trefoil_betaRight]
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
  · -- Below the vertical arc: the disc `R`, through the lift `(1/4 + s - 1, H + δ)`.
    simp only [trefoilArcLength_zero, trefoilCrossing_zero] at hs ⊢
    have hu : 1 / 4 + s ∈ Ioo (1 / 4 : ℝ) (3 / 4) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hH := add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_quarter_threeQuarters hu
    have hsub := sub_one_add_circleTimesSphereHeight_neg_quarter (1 / 4 + s)
    filter_upwards [Ioo_mem_nhdsLT (neg_neg_of_pos hH.1)] with δ hδ
    refine ⟨(1 / 4 + s - 1, 1 / 4 + s + circleTimesSphereHeight (-1 / 4) (1 / 4 + s : ℝ) + δ),
      mk_mem_trefoilBand_zero_of_lt ⟨by linarith [hs.1], by linarith [hs.2]⟩
        (by linarith [hδ.1]) ?_ (by linarith [hδ.2, hH.2]) ?_,
      by rw [← ofProd_mk_add_one_left, sub_add_cancel]⟩ <;>
      rw [hsub] <;> linarith [hδ.1, hδ.2, hH.2]
  · -- Inside the rainbow above `α`: the bigon `B_w`.
    simp only [trefoilArcLength_one, trefoilCrossing_one] at hs ⊢
    have hu : 3 / 4 + s ∈ Ioo (3 / 4 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hH := add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_threeQuarters_one hu
    filter_upwards [Ioo_mem_nhdsLT (show 1 - (3 / 4 + s +
        circleTimesSphereHeight (-1 / 4) (3 / 4 + s : ℝ)) < 0 by linarith [hH.1])] with δ hδ
    exact ⟨_, mk_mem_trefoilBand_one.2 ⟨hu, by linarith [hδ.1], by linarith [hδ.2]⟩, rfl⟩
  · -- Below the rainbow below `α`: the disc `R`, through the lift `(s, H + δ + 1)`.
    simp only [trefoilArcLength_two, trefoilCrossing_two, zero_add] at hs ⊢
    have hH := add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_zero_quarter hs
    filter_upwards [Ioo_mem_nhdsLT (show (-1 / 2 : ℝ) < 0 by norm_num)] with δ hδ
    exact ⟨_, mk_mem_trefoilBand_zero_of_lt ⟨by linarith [hs.1], by linarith [hs.2]⟩
      (by linarith [hδ.1, hH.1]) (by linarith [hδ.1]) (by linarith [hδ.2, hH.2])
      (by linarith [hδ.2]), ofProd_mk_add_one_right _ _⟩

end HeegaardRegionSystem

end TauCeti
