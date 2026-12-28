/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Triple.PushOff.Torus
public import TauCeti.Topology.ConnectedComponents
public import TauCeti.Topology.Order.RegionBetween
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Algebra.AddCircle
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TwoPiMul
import TauCeti.Topology.Circle.AddCircle
import TauCeti.Topology.Homeomorph.RegionBetween
import TauCeti.Topology.Homeomorph.SetCongr
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus
import TauCeti.Topology.Maps.IsOpenMap
import Mathlib.Tactic.FinCases

/-!
# The regions of the push-off triple on the torus

Fix `0 < ε < 1`. On the torus `T² = ℝ² / ℤ²` let `α` be the circle `y = 0`, `β` the circle
`x = 0` and `γ` the graph `x = ε cos (2π y)` of `TauCeti.torusPushOffHeight ε` over the second
coordinate (`TauCeti.torusPushOffCurves`). This is the triple diagram whose incidence data, triangle
domains, periodic domains and Maslov indices are
`TauCeti.HeegaardTripleRegionSystem.torusPushOffTriple`: `γ` is a push-off of `β` by a small
Hamiltonian isotopy, meeting it in `θ₀ = (0, 1 / 4)` and `θ₁ = (0, 3 / 4)`. This file identifies
the regions of that incidence data with the complementary regions of the three curves.

**The equations of the curves.** A point `([x], [y])` of the torus, `x, y ∈ ℝ`, lies on `α` exactly
when `y ∈ ℤ`, on `β` exactly when `x ∈ ℤ`, and on `γ` exactly when `x - ε cos (2π y) ∈ ℤ`
(`TauCeti.coe_mem_torusPushOffCurves_iff`). Writing
`c(y) = ε cos (2π y)`, the curve `γ` lies to the right of `β` over `-1 / 4 < y < 1 / 4`, where
`c > 0`, and to its left over `1 / 4 < y < 3 / 4`, where `c < 0`.

**The regions.** `TauCeti.torusPushOffRegion ε r`, for `r : Fin 4`, is the image in the torus of an
open band between two graphs `x = φ(y)` and `x = φ'(y)` over an interval of the `y`-axis:

* `R₀`, the disc `H`: the band `max (c y) 0 < x < 1 + min (c y) 0` over `0 < y < 1`, the annulus
  outside the two bigons cut open along `α`;
* `R₁`, the small triangle `Δ`: the band `0 < x < c y` over `0 < y < 1 / 4`;
* `R₂`, the triangle `Δ'`: the band `0 < x < c y` over `3 / 4 < y < 1`;
* `R₃`, the bigon `B₂`: the band `c y < x < 0` over `1 / 4 < y < 3 / 4`.

These four sets are open (`TauCeti.isOpen_torusPushOffRegion`), connected
(`TauCeti.isConnected_torusPushOffRegion`) and pairwise disjoint
(`TauCeti.pairwise_disjoint_torusPushOffRegion`), and they cover the complement of `α ∪ β ∪ γ`
exactly (`TauCeti.iUnion_torusPushOffRegion`). So they are its connected components
(`TauCeti.connectedComponentIn_eq_torusPushOffRegion`), and `r ↦ R_r` is a bijection from `Fin 4`
onto the components (`TauCeti.torusPushOffRegionEquiv`). The quotient map `ℝ² → T²` is injective
on each band, and a band between two strictly ordered continuous graphs over an interval is
homeomorphic to an open rectangle (`TauCeti.regionBetweenHomeomorph`), so every region is an open
disc (`TauCeti.nonempty_homeomorph_torusPushOffRegion_ball`). This is the topology behind the Euler
characteristic one that the Maslov index computations of
`TauCeti.LowDimTopology.Heegaard.Triple.PushOff.Torus` assign to every region.

**Incidences.** The labels of `torusPushOffTriple` are those of the torus. Along `α`, oriented by
increasing `x`, the points are `x₀ = (0, 0)` and `w₀ = (ε, 0)`, and the left normal of `α` is
`(0, 1)`: the points `(t, δ)` for a small `δ > 0` and `t` on the arc of `α` starting at a point `a`
lie in the region `alphaLeft a`, and for a small `δ < 0` in the region `alphaRight a`
(`TauCeti.HeegaardTripleRegionSystem.eventually_mem_torusPushOffRegion_alphaLeft_inl` and its three
companions for `α`). Along `β`, oriented by increasing `y`, the points are `x₀`, `θ₀`, `θ₁`, and its
left normal is `(-1, 0)`, so the points `(-δ, y)` lie in `betaLeft a` for a small `δ > 0` and in
`betaRight a` for a small `δ < 0`. Along `γ`, also oriented by increasing `y`, the points are `w₀`,
`θ₀`, `θ₁`; since `γ` is a graph over the `y`-axis, the horizontal direction `(-1, 0)` points to its
left, and the points `(c y - δ, y)` lie in `gammaLeft a` for a small `δ > 0` and in `gammaRight a`
for a small `δ < 0`. The left normal of a direction `u` is its rotation `(-u₁, u₀)` by a quarter
turn, for the standard orientation of the torus. The basepoint region `0` of `torusPushOffTriple` is
the disc `H`.

## Main definitions

* `TauCeti.torusPushOffHeight`: the function `θ ↦ ε cos (2π θ)` on the circle, whose graph is `γ`.
* `TauCeti.torusPushOffCurves`: the union `α ∪ β ∪ γ` of the three curves on the torus.
* `TauCeti.torusPushOffRegion`: the region `R_r` of the triple.
* `TauCeti.torusPushOffRegionEquiv`: `Fin 4` is the set of connected components of the complement
  of `α ∪ β ∪ γ`.

## Main results

* `TauCeti.coe_mem_torusPushOffCurves_iff`: the equations of the three curves.
* `TauCeti.iUnion_torusPushOffRegion`, `TauCeti.pairwise_disjoint_torusPushOffRegion`: the regions
  partition the complement of `α ∪ β ∪ γ`.
* `TauCeti.connectedComponentIn_eq_torusPushOffRegion`: the regions are the connected components of
  the complement of `α ∪ β ∪ γ`.
* `TauCeti.nonempty_homeomorph_torusPushOffRegion_ball`: every region is an open disc.
* `TauCeti.HeegaardTripleRegionSystem.eventually_mem_torusPushOffRegion_alphaLeft_inl` and its
  fifteen companions: the regions of `torusPushOffTriple` to either side of its arcs are those of
  the torus.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.1 (pointed Heegaard diagrams and
  their regions) and §9 (triples in which `γ` is obtained from `β` by a small isotopy).

The construction and the sequence of results follow those of the analogue for the diagram of
`S¹ × S²`, `TauCeti.LowDimTopology.Heegaard.CircleTimesSphere.Torus.Region`, whose second curve is
likewise a graph.
-/

public section

noncomputable section

open Filter Function Set Topology Real

namespace TauCeti

/-- The function `θ ↦ ε cos (2π θ)` on the circle `ℝ / ℤ`, whose graph over the second coordinate
of the torus is the push-off `γ` of the triple
`TauCeti.HeegaardTripleRegionSystem.torusPushOffTriple`: `ε` times the real part of
`AddCircle.toCircle θ`. -/
def torusPushOffHeight (ε : ℝ) : C(UnitAddCircle, ℝ) where
  toFun θ := ε * (AddCircle.toCircle θ : ℂ).re
  continuous_toFun :=
    continuous_const.mul (Complex.continuous_re.comp
      (continuous_subtypeVal.comp AddCircle.continuous_toCircle))

theorem torusPushOffHeight_apply (ε : ℝ) (θ : UnitAddCircle) :
    torusPushOffHeight ε θ = ε * (AddCircle.toCircle θ : ℂ).re :=
  (rfl)

@[simp]
theorem torusPushOffHeight_coe (ε t : ℝ) :
    torusPushOffHeight ε (t : UnitAddCircle) = ε * cos (2 * π * t) := by
  rw [torusPushOffHeight_apply, AddCircle.re_toCircle_coe, div_one]

/-- **The three curves of the push-off triple on the torus.** The union of `α`, the circle
`y = 0`, `β`, the circle `x = 0`, and `γ`, the graph `x = ε cos (2π y)` of
`TauCeti.torusPushOffHeight ε` over the second coordinate, on the torus `T² = ℝ² / ℤ²`. -/
def torusPushOffCurves (ε : ℝ) : Set (UnitAddTorus (Fin 2)) :=
  {p | p 1 = 0} ∪ {p | p 0 = 0} ∪ {p | p 0 = (torusPushOffHeight ε (p 1) : UnitAddCircle)}

/-- A point of the torus lies on `α ∪ β ∪ γ` exactly when its second coordinate is `0`, its first
coordinate is `0`, or its first coordinate is the height of `γ` at its second coordinate. -/
theorem mem_torusPushOffCurves_iff {ε : ℝ} {p : UnitAddTorus (Fin 2)} :
    p ∈ torusPushOffCurves ε ↔
      p 1 = 0 ∨ p 0 = 0 ∨ p 0 = (torusPushOffHeight ε (p 1) : UnitAddCircle) := by
  simp only [torusPushOffCurves, mem_union, mem_ofPred_eq, or_assoc]

/-- **The equations of the three curves.** The point `([x], [y])` of the torus lies on
`α ∪ β ∪ γ` exactly when `[y] = 0`, `[x] = 0` or `[x] = [ε cos (2π y)]`. -/
theorem coe_mem_torusPushOffCurves_iff {ε : ℝ} (x y : ℝ) :
    ![(x : UnitAddCircle), (y : UnitAddCircle)] ∈ torusPushOffCurves ε ↔
      (y : UnitAddCircle) = 0 ∨ (x : UnitAddCircle) = 0 ∨
        (x : UnitAddCircle) = ((ε * cos (2 * π * y) : ℝ) : UnitAddCircle) := by
  simp [mem_torusPushOffCurves_iff]

/-- The point `([x], [y])` of the torus, for `q = (y, x)`: `TauCeti.UnitAddTorus.ofProd` after
swapping the coordinates. The first entry `y` of `q` is the coordinate over which `γ` is a graph,
the base of the bands below. -/
private def pushOffTorusMk (q : ℝ × ℝ) : UnitAddTorus (Fin 2) :=
  UnitAddTorus.ofProd q.swap

/-- The point `pushOffTorusMk (y, x)` is `([x], [y])`. -/
private theorem pushOffTorusMk_mk (y x : ℝ) :
    pushOffTorusMk (y, x) = ![(x : UnitAddCircle), (y : UnitAddCircle)] :=
  UnitAddTorus.ofProd_def (x, y)

/-- The lower graphs of the bands, as functions of `y`. -/
private def pushOffLower (ε : ℝ) : Fin 4 → ℝ → ℝ :=
  ![fun y ↦ max (ε * cos (2 * π * y)) 0, 0, 0, fun y ↦ ε * cos (2 * π * y)]

/-- The upper graphs of the bands, as functions of `y`. -/
private def pushOffUpper (ε : ℝ) : Fin 4 → ℝ → ℝ :=
  ![fun y ↦ 1 + min (ε * cos (2 * π * y)) 0, fun y ↦ ε * cos (2 * π * y),
    fun y ↦ ε * cos (2 * π * y), 0]

/-- The bases of the bands, intervals of the `y`-axis. -/
private def pushOffBase : Fin 4 → Set ℝ :=
  ![Ioo 0 1, Ioo 0 (1 / 4), Ioo (3 / 4) 1, Ioo (1 / 4) (3 / 4)]

/-- The open bands of `ℝ²`, with the coordinate `y` first, whose images in the torus are the
regions of the push-off triple. -/
private def pushOffBand (ε : ℝ) (r : Fin 4) : Set (ℝ × ℝ) :=
  regionBetween (pushOffLower ε r) (pushOffUpper ε r) (pushOffBase r)

/-- **The regions of the push-off triple on the torus.** With `c(y) = ε cos (2π y)`, these are the
images in the torus `T² = ℝ² / ℤ²` of the points `(x, y)` of the open bands

* `max (c y) 0 < x < 1 + min (c y) 0` over `0 < y < 1`, for `r = 0`: the disc `H`;
* `0 < x < c y` over `0 < y < 1 / 4`, for `r = 1`: the small triangle `Δ`;
* `0 < x < c y` over `3 / 4 < y < 1`, for `r = 2`: the triangle `Δ'`;
* `c y < x < 0` over `1 / 4 < y < 3 / 4`, for `r = 3`: the bigon `B₂`.

For `0 < ε < 1` these are the connected components of the complement of the three curves `α`,
`β` and `γ` (`TauCeti.torusPushOffRegionEquiv`). -/
def torusPushOffRegion (ε : ℝ) (r : Fin 4) : Set (UnitAddTorus (Fin 2)) :=
  pushOffTorusMk '' pushOffBand ε r

variable {ε : ℝ}

private theorem mk_mem_pushOffBand_zero {y x : ℝ} :
    (y, x) ∈ pushOffBand ε 0 ↔ y ∈ Ioo (0 : ℝ) 1 ∧ max (ε * cos (2 * π * y)) 0 < x ∧
      x < 1 + min (ε * cos (2 * π * y)) 0 :=
  Iff.rfl

private theorem mk_mem_pushOffBand_one {y x : ℝ} :
    (y, x) ∈ pushOffBand ε 1 ↔ y ∈ Ioo (0 : ℝ) (1 / 4) ∧ 0 < x ∧ x < ε * cos (2 * π * y) :=
  Iff.rfl

private theorem mk_mem_pushOffBand_two {y x : ℝ} :
    (y, x) ∈ pushOffBand ε 2 ↔ y ∈ Ioo (3 / 4 : ℝ) 1 ∧ 0 < x ∧ x < ε * cos (2 * π * y) :=
  Iff.rfl

private theorem mk_mem_pushOffBand_three {y x : ℝ} :
    (y, x) ∈ pushOffBand ε 3 ↔ y ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ ε * cos (2 * π * y) < x ∧ x < 0 :=
  Iff.rfl

/-- A point lies in the disc `R₀` exactly when it has a lift `(x, y) ∈ ℝ²` with `0 < y < 1` and
`max (c y) 0 < x < 1 + min (c y) 0`, where `c y = ε cos (2π y)`. -/
theorem mem_torusPushOffRegion_zero_iff {p : UnitAddTorus (Fin 2)} :
    p ∈ torusPushOffRegion ε 0 ↔
      ∃ x y : ℝ, ![(x : UnitAddCircle), (y : UnitAddCircle)] = p ∧ y ∈ Ioo (0 : ℝ) 1 ∧
        max (ε * cos (2 * π * y)) 0 < x ∧ x < 1 + min (ε * cos (2 * π * y)) 0 :=
  ⟨fun ⟨⟨y, x⟩, h, hp⟩ ↦ ⟨x, y, (pushOffTorusMk_mk y x).symm.trans hp, h⟩,
    fun ⟨x, y, hp, h⟩ ↦ ⟨(y, x), h, (pushOffTorusMk_mk y x).trans hp⟩⟩

/-- A point lies in the small triangle `R₁` exactly when it has a lift `(x, y) ∈ ℝ²` with
`0 < y < 1 / 4` and `0 < x < ε cos (2π y)`. -/
theorem mem_torusPushOffRegion_one_iff {p : UnitAddTorus (Fin 2)} :
    p ∈ torusPushOffRegion ε 1 ↔
      ∃ x y : ℝ, ![(x : UnitAddCircle), (y : UnitAddCircle)] = p ∧ y ∈ Ioo (0 : ℝ) (1 / 4) ∧
        0 < x ∧ x < ε * cos (2 * π * y) :=
  ⟨fun ⟨⟨y, x⟩, h, hp⟩ ↦ ⟨x, y, (pushOffTorusMk_mk y x).symm.trans hp, h⟩,
    fun ⟨x, y, hp, h⟩ ↦ ⟨(y, x), h, (pushOffTorusMk_mk y x).trans hp⟩⟩

/-- A point lies in the triangle `R₂` exactly when it has a lift `(x, y) ∈ ℝ²` with
`3 / 4 < y < 1` and `0 < x < ε cos (2π y)`. -/
theorem mem_torusPushOffRegion_two_iff {p : UnitAddTorus (Fin 2)} :
    p ∈ torusPushOffRegion ε 2 ↔
      ∃ x y : ℝ, ![(x : UnitAddCircle), (y : UnitAddCircle)] = p ∧ y ∈ Ioo (3 / 4 : ℝ) 1 ∧
        0 < x ∧ x < ε * cos (2 * π * y) :=
  ⟨fun ⟨⟨y, x⟩, h, hp⟩ ↦ ⟨x, y, (pushOffTorusMk_mk y x).symm.trans hp, h⟩,
    fun ⟨x, y, hp, h⟩ ↦ ⟨(y, x), h, (pushOffTorusMk_mk y x).trans hp⟩⟩

/-- A point lies in the bigon `R₃` exactly when it has a lift `(x, y) ∈ ℝ²` with
`1 / 4 < y < 3 / 4` and `ε cos (2π y) < x < 0`. -/
theorem mem_torusPushOffRegion_three_iff {p : UnitAddTorus (Fin 2)} :
    p ∈ torusPushOffRegion ε 3 ↔
      ∃ x y : ℝ, ![(x : UnitAddCircle), (y : UnitAddCircle)] = p ∧ y ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧
        ε * cos (2 * π * y) < x ∧ x < 0 :=
  ⟨fun ⟨⟨y, x⟩, h, hp⟩ ↦ ⟨x, y, (pushOffTorusMk_mk y x).symm.trans hp, h⟩,
    fun ⟨x, y, hp, h⟩ ↦ ⟨(y, x), h, (pushOffTorusMk_mk y x).trans hp⟩⟩

/-! ### The height of `γ` -/

/-- Over the base `0 < y < 1 / 4` of the small triangle `Δ`, the height of `γ` is positive. -/
private theorem pushOffHeight_pos_of_mem_Ioo_zero (hε : 0 < ε) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) (1 / 4)) : 0 < ε * cos (2 * π * y) :=
  mul_pos hε (cos_two_pi_mul_pos_of_mem_Ioo ⟨by linarith [hy.1], hy.2⟩)

/-- Over the base `3 / 4 < y < 1` of the triangle `Δ'`, the height of `γ` is positive. -/
private theorem pushOffHeight_pos_of_mem_Ioo_one (hε : 0 < ε) {y : ℝ}
    (hy : y ∈ Ioo (3 / 4 : ℝ) 1) : 0 < ε * cos (2 * π * y) := by
  rw [← sub_add_cancel y 1, cos_two_pi_mul_add_one]
  exact mul_pos hε (cos_two_pi_mul_pos_of_mem_Ioo ⟨by linarith [hy.1], by linarith [hy.2]⟩)

/-- Over the base `1 / 4 < y < 3 / 4` of the bigon `B₂`, the height of `γ` is negative. -/
private theorem pushOffHeight_neg (hε : 0 < ε) {y : ℝ} (hy : y ∈ Ioo (1 / 4 : ℝ) (3 / 4)) :
    ε * cos (2 * π * y) < 0 :=
  mul_neg_of_pos_of_neg hε (cos_two_pi_mul_neg_of_mem_Ioo hy)

/-- The height of `γ` stays strictly between `-1` and `1` for `0 < ε < 1`. -/
private theorem abs_pushOffHeight_lt_one (hε : 0 < ε) (hε₁ : ε < 1) (y : ℝ) :
    -1 < ε * cos (2 * π * y) ∧ ε * cos (2 * π * y) < 1 :=
  ⟨by nlinarith [neg_one_le_cos (2 * π * y)], by nlinarith [cos_le_one (2 * π * y)]⟩

/-- For `0 < ε < 1` the band of the disc `H` has fibres of positive length. -/
private theorem max_pushOffHeight_lt_one_add_min (hε : 0 < ε) (hε₁ : ε < 1) (y : ℝ) :
    max (ε * cos (2 * π * y)) 0 < 1 + min (ε * cos (2 * π * y)) 0 := by
  rw [← sub_lt_iff_lt_add, max_sub_min_eq_abs', sub_zero]
  exact abs_lt.2 (abs_pushOffHeight_lt_one hε hε₁ y)

/-- Over `0 < y < 1`, the height of `γ` is positive only over `0 < y < 1 / 4` and
`3 / 4 < y < 1`, and negative only over `1 / 4 < y < 3 / 4`. -/
private theorem mem_Ioo_of_pushOffHeight (hε : 0 < ε) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    (0 < ε * cos (2 * π * y) → y ∈ Ioo (0 : ℝ) (1 / 4) ∨ y ∈ Ioo (3 / 4 : ℝ) 1) ∧
      (ε * cos (2 * π * y) < 0 → y ∈ Ioo (1 / 4 : ℝ) (3 / 4)) := by
  have h₁ : cos (2 * π * (1 / 4)) = 0 := by
    rw [show 2 * π * (1 / 4) = π / 2 by ring, cos_pi_div_two]
  have h₃ : cos (2 * π * (3 / 4)) = 0 := by
    rw [show 2 * π * (3 / 4) = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero]
  rcases lt_trichotomy y (1 / 4) with hy₁ | rfl | hy₁
  · have := pushOffHeight_pos_of_mem_Ioo_zero hε ⟨hy.1, hy₁⟩
    exact ⟨fun _ ↦ .inl ⟨hy.1, hy₁⟩, fun h ↦ absurd h this.not_gt⟩
  · rw [h₁, mul_zero]
    exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ absurd h (lt_irrefl 0)⟩
  rcases lt_trichotomy y (3 / 4) with hy₃ | rfl | hy₃
  · have := pushOffHeight_neg hε ⟨hy₁, hy₃⟩
    exact ⟨fun h ↦ absurd h this.not_gt, fun _ ↦ ⟨hy₁, hy₃⟩⟩
  · rw [h₃, mul_zero]
    exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ absurd h (lt_irrefl 0)⟩
  · have := pushOffHeight_pos_of_mem_Ioo_one hε ⟨hy₃, hy.2⟩
    exact ⟨fun _ ↦ .inr ⟨hy₃, hy.2⟩, fun h ↦ absurd h this.not_gt⟩

/-! ### Lifts to the plane -/

/-- The map `(y, x) ↦ ([x], [y])` from `ℝ²` to the torus is open. -/
private theorem isOpenMap_pushOffTorusMk : IsOpenMap pushOffTorusMk :=
  UnitAddTorus.isOpenMap_ofProd.comp (Homeomorph.prodComm ℝ ℝ).isOpenMap

/-- The map `(y, x) ↦ ([x], [y])` from `ℝ²` to the torus is continuous. -/
private theorem continuous_pushOffTorusMk : Continuous pushOffTorusMk :=
  UnitAddTorus.continuous_ofProd.comp continuous_swap

/-- Every point of the torus is `([x], [y])` for some `0 ≤ y < 1` and `0 ≤ x < 1`. -/
private theorem exists_pushOffTorusMk_eq (p : UnitAddTorus (Fin 2)) :
    ∃ y ∈ Ico (0 : ℝ) 1, ∃ x ∈ Ico (0 : ℝ) 1, pushOffTorusMk (y, x) = p := by
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, h⟩ := UnitAddTorus.surjOn_ofProd_Ico_prod_Ico (mem_univ p)
  exact ⟨y, hy, x, hx, h⟩

/-- The point `([x], [y])` lies on `α ∪ β ∪ γ` exactly when `[y] = 0`, `[x] = 0` or
`[x] = [ε cos (2π y)]`. -/
private theorem pushOffTorusMk_mem_curves_iff {q : ℝ × ℝ} :
    pushOffTorusMk q ∈ torusPushOffCurves ε ↔ (q.1 : UnitAddCircle) = 0 ∨
      (q.2 : UnitAddCircle) = 0 ∨
        (q.2 : UnitAddCircle) = ((ε * cos (2 * π * q.1) : ℝ) : UnitAddCircle) := by
  obtain ⟨y, x⟩ := q
  rw [pushOffTorusMk_mk]
  exact coe_mem_torusPushOffCurves_iff x y

/-- The point `(a, b)` of the torus lies in `R_r` when it has a lift `(x, y)` with `(y, x)` in the
band of `r`. -/
private theorem mem_torusPushOffRegion_of_lift {a b x y : ℝ} {r : Fin 4} (hx : ∃ m : ℤ, x - a = m)
    (hy : ∃ n : ℤ, y - b = n) (h : (y, x) ∈ pushOffBand ε r) :
    ![(a : UnitAddCircle), (b : UnitAddCircle)] ∈ torusPushOffRegion ε r := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  refine ⟨(y, x), h, ?_⟩
  have hxy : (y, x).swap = (a, b) + ((m : ℝ), (n : ℝ)) := by
    ext <;> simp <;> linarith
  rw [pushOffTorusMk, hxy, UnitAddTorus.ofProd_add_intCast, UnitAddTorus.ofProd_def]

/-- Each base lies in `0 < y < 1`. -/
private theorem pushOffBase_subset (r : Fin 4) : pushOffBase r ⊆ Ioo 0 1 := by
  fin_cases r <;> simp only [pushOffBase] <;> exact Ioo_subset_Ioo (by norm_num) (by norm_num)

/-- The graphs bounding the bands are continuous. -/
private theorem continuous_pushOffLower (ε : ℝ) (r : Fin 4) : Continuous (pushOffLower ε r) := by
  have h : Continuous fun y : ℝ ↦ ε * cos (2 * π * y) := by fun_prop
  fin_cases r
  exacts [h.max continuous_const, continuous_zero, continuous_zero, h]

/-- The graphs bounding the bands are continuous. -/
private theorem continuous_pushOffUpper (ε : ℝ) (r : Fin 4) : Continuous (pushOffUpper ε r) := by
  have h : Continuous fun y : ℝ ↦ ε * cos (2 * π * y) := by fun_prop
  fin_cases r
  exacts [continuous_const.add (h.min continuous_const), h, h, continuous_zero]

/-- For `0 < ε < 1` the lower graph of each band lies strictly below the upper one over its
base. -/
private theorem pushOffLower_lt_pushOffUpper (hε : 0 < ε) (hε₁ : ε < 1) (r : Fin 4) :
    ∀ y ∈ pushOffBase r, pushOffLower ε r y < pushOffUpper ε r y := by
  intro y hy
  fin_cases r
  · exact max_pushOffHeight_lt_one_add_min hε hε₁ y
  · exact pushOffHeight_pos_of_mem_Ioo_zero hε hy
  · exact pushOffHeight_pos_of_mem_Ioo_one hε hy
  · exact pushOffHeight_neg hε hy

/-- The bases are open intervals. -/
private theorem exists_pushOffBase_eq_Ioo (r : Fin 4) :
    ∃ a b : ℝ, a < b ∧ pushOffBase r = Ioo a b := by
  fin_cases r
  exacts [⟨0, 1, by norm_num, rfl⟩, ⟨0, 1 / 4, by norm_num, rfl⟩, ⟨3 / 4, 1, by norm_num, rfl⟩,
    ⟨1 / 4, 3 / 4, by norm_num, rfl⟩]

/-- The bands are open. -/
private theorem isOpen_pushOffBand (ε : ℝ) (r : Fin 4) : IsOpen (pushOffBand ε r) := by
  obtain ⟨a, b, -, hab⟩ := exists_pushOffBase_eq_Ioo r
  exact isOpen_regionBetween (hab ▸ isOpen_Ioo) (continuous_pushOffLower ε r).continuousOn
    (continuous_pushOffUpper ε r).continuousOn

/-! ### The regions partition the complement of `α ∪ β ∪ γ` -/

/-- For every `ε`, each region `R_r` is open in the torus. -/
theorem isOpen_torusPushOffRegion (ε : ℝ) (r : Fin 4) : IsOpen (torusPushOffRegion ε r) :=
  isOpenMap_pushOffTorusMk _ (isOpen_pushOffBand ε r)

/-- **The regions are connected.** For `0 < ε < 1`, each region `R_r` is connected: it is the
image of a band between two strictly ordered continuous graphs over an interval. -/
theorem isConnected_torusPushOffRegion (hε : 0 < ε) (hε₁ : ε < 1) (r : Fin 4) :
    IsConnected (torusPushOffRegion ε r) := by
  obtain ⟨a, b, hab, hbase⟩ := exists_pushOffBase_eq_Ioo r
  refine IsConnected.image ?_ _ continuous_pushOffTorusMk.continuousOn
  exact isConnected_regionBetween (hbase ▸ isConnected_Ioo hab)
    (continuous_pushOffLower ε r).continuousOn (continuous_pushOffUpper ε r).continuousOn
    (pushOffLower_lt_pushOffUpper hε hε₁ r)

/-- Two lifts `(y, x)` and `(y', x')` of a common point, with `y` and `y'` in bases of bands, have
`y = y'`, and `x - x'` is an integer. -/
private theorem eq_and_exists_int_of_pushOffTorusMk_eq {j k : Fin 4} {y x y' x' : ℝ}
    (hy : y ∈ pushOffBase j) (hy' : y' ∈ pushOffBase k)
    (h : pushOffTorusMk (y, x) = pushOffTorusMk (y', x')) : y = y' ∧ ∃ n : ℤ, x - x' = n := by
  have hy₀ := pushOffBase_subset j hy
  have hy₀' := pushOffBase_subset k hy'
  rw [pushOffTorusMk_mk, pushOffTorusMk_mk] at h
  exact ⟨AddCircle.eq_of_coe_eq_of_abs_sub_lt (congrFun h 1)
      (abs_lt.2 ⟨by linarith [hy₀.1, hy₀'.2], by linarith [hy₀.2, hy₀'.1]⟩),
    UnitAddCircle.coe_eq_coe_iff.1 (congrFun h 0)⟩

/-- Over a point `y`, the bands of the triangles and the bigon lie strictly between `min c 0` and
`max c 0`, where `c = ε cos (2π y)`. -/
private theorem min_lt_and_lt_max_of_mem_pushOffBand {k : Fin 4} (hk : k ≠ 0) {y x : ℝ}
    (h : (y, x) ∈ pushOffBand ε k) :
    min (ε * cos (2 * π * y)) 0 < x ∧ x < max (ε * cos (2 * π * y)) 0 := by
  fin_cases k
  · exact absurd rfl hk
  · obtain ⟨-, h₀, h₁⟩ := mk_mem_pushOffBand_one.1 h
    exact ⟨(min_le_right _ _).trans_lt h₀, h₁.trans_le (le_max_left _ _)⟩
  · obtain ⟨-, h₀, h₁⟩ := mk_mem_pushOffBand_two.1 h
    exact ⟨(min_le_right _ _).trans_lt h₀, h₁.trans_le (le_max_left _ _)⟩
  · obtain ⟨-, h₀, h₁⟩ := mk_mem_pushOffBand_three.1 h
    exact ⟨(min_le_left _ _).trans_lt h₀, h₁.trans_le (le_max_right _ _)⟩

/-- The disc `H` is disjoint from the other regions. Two lifts `(y, x)` in its band and `(y, x')`
in another band of a common point have `max c 0 < x < 1 + min c 0` and `min c 0 < x' < max c 0`,
so that `0 < x - x' < 1`. -/
private theorem disjoint_torusPushOffRegion_zero {k : Fin 4} (hk : k ≠ 0) :
    Disjoint (torusPushOffRegion ε 0) (torusPushOffRegion ε k) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨⟨y, x⟩, hp, rfl⟩ ⟨⟨y', x'⟩, hq, hpq⟩
  have hy : y ∈ pushOffBase 0 := hp.1
  have hy' : y' ∈ pushOffBase k := hq.1
  obtain ⟨rfl, n, hn⟩ := eq_and_exists_int_of_pushOffTorusMk_eq hy hy' hpq.symm
  obtain ⟨-, hp₀, hp₁⟩ := mk_mem_pushOffBand_zero.1 hp
  obtain ⟨hq₀, hq₁⟩ := min_lt_and_lt_max_of_mem_pushOffBand hk hq
  have h₁ : (0 : ℝ) < n := by linarith
  have h₂ : (n : ℝ) < 1 := by linarith
  have : 0 < n := by exact_mod_cast h₁
  have : n < 1 := by exact_mod_cast h₂
  omega

/-- The triangles and the bigon are pairwise disjoint: their bases are. -/
private theorem disjoint_torusPushOffRegion_of_ne_zero {j k : Fin 4} (hj : j ≠ 0) (hk : k ≠ 0)
    (hjk : j ≠ k) : Disjoint (torusPushOffRegion ε j) (torusPushOffRegion ε k) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨⟨y, x⟩, hp, rfl⟩ ⟨⟨y', x'⟩, hq, hpq⟩
  have hy : y ∈ pushOffBase j := hp.1
  have hy' : y' ∈ pushOffBase k := hq.1
  obtain ⟨rfl, -⟩ := eq_and_exists_int_of_pushOffTorusMk_eq hy hy' hpq.symm
  clear hp hq hpq
  fin_cases j <;> fin_cases k <;> simp_all [pushOffBase] <;> linarith

/-- **The regions are pairwise disjoint.** For every `ε`, the regions `R₀`, `R₁`, `R₂`, `R₃` are
pairwise disjoint. -/
theorem pairwise_disjoint_torusPushOffRegion (ε : ℝ) :
    Pairwise (Disjoint on (torusPushOffRegion ε)) := by
  intro j k hjk
  by_cases hj : j = 0
  · subst hj
    exact disjoint_torusPushOffRegion_zero (Ne.symm hjk)
  by_cases hk : k = 0
  · subst hk
    exact (disjoint_torusPushOffRegion_zero hj).symm
  exact disjoint_torusPushOffRegion_of_ne_zero hj hk hjk

/-- **The regions avoid the three curves.** A lift `(y, x)` of a point of a region has `y ∉ ℤ`,
`x ∉ ℤ` and `x - ε cos (2π y) ∉ ℤ`. -/
private theorem torusPushOffRegion_subset_compl (hε : 0 < ε) (hε₁ : ε < 1) (r : Fin 4) :
    torusPushOffRegion ε r ⊆ (torusPushOffCurves ε)ᶜ := by
  rintro _ ⟨⟨y, x⟩, hp, rfl⟩
  rw [mem_compl_iff, pushOffTorusMk_mem_curves_iff, ← (AddCircle.coe_zero 1 :
    ((0 : ℝ) : UnitAddCircle) = 0)]
  dsimp only
  have hy := pushOffBase_subset r hp.1
  have hc := abs_pushOffHeight_lt_one hε hε₁ y
  -- Two reals less than `1` apart have distinct images in the circle.
  have hne {a b : ℝ} (h₁ : a < b) (h₂ : b < a + 1) : (a : UnitAddCircle) ≠ b :=
    AddCircle.coe_ne_coe_of_lt_of_lt_add h₁ h₂
  refine not_or.2 ⟨(hne hy.1 (by linarith [hy.2])).symm, ?_⟩
  fin_cases r
  · obtain ⟨-, hp₀, hp₁⟩ := mk_mem_pushOffBand_zero.1 hp
    have h₁ := (le_max_left _ _).trans_lt hp₀
    have h₂ := (le_max_right _ _).trans_lt hp₀
    have h₃ := min_le_left (ε * cos (2 * π * y)) 0
    have h₄ := min_le_right (ε * cos (2 * π * y)) 0
    exact not_or.2 ⟨(hne h₂ (by linarith)).symm,
      (hne h₁ (by linarith)).symm⟩
  · obtain ⟨-, hp₀, hp₁⟩ := mk_mem_pushOffBand_one.1 hp
    exact not_or.2 ⟨(hne hp₀ (by linarith)).symm,
      hne hp₁ (by linarith)⟩
  · obtain ⟨-, hp₀, hp₁⟩ := mk_mem_pushOffBand_two.1 hp
    exact not_or.2 ⟨(hne hp₀ (by linarith)).symm,
      hne hp₁ (by linarith)⟩
  · obtain ⟨-, hp₀, hp₁⟩ := mk_mem_pushOffBand_three.1 hp
    exact not_or.2 ⟨hne hp₁ (by linarith),
      (hne hp₀ (by linarith)).symm⟩

/-- **The regions cover the complement of the three curves.** For `0 < ε < 1`, the union of the
regions `R_r` is the complement of `α ∪ β ∪ γ`. -/
theorem iUnion_torusPushOffRegion (hε : 0 < ε) (hε₁ : ε < 1) :
    ⋃ r, torusPushOffRegion ε r = (torusPushOffCurves ε)ᶜ := by
  refine (iUnion_subset (torusPushOffRegion_subset_compl hε hε₁)).antisymm fun p hp ↦ ?_
  -- Lift `p` to `([x], [y])` with `0 ≤ x < 1` and `0 ≤ y < 1`. Then `y ≠ 0`, `x ≠ 0`, and
  -- `x ≠ c`, `c + 1` for the height `c = ε cos (2π y)` of `γ`; place `x` according to the sign
  -- of `c`.
  obtain ⟨y, hy, x, hx, rfl⟩ := exists_pushOffTorusMk_eq p
  rw [mem_compl_iff, pushOffTorusMk_mem_curves_iff, not_or, not_or] at hp
  obtain ⟨hα, hβ, hγ⟩ := hp
  dsimp only at hα hβ hγ
  have hc := abs_pushOffHeight_lt_one hε hε₁ y
  have hy₀ : 0 < y := hy.1.lt_of_ne fun h ↦ hα (by rw [← h, AddCircle.coe_zero])
  have hx₀ : 0 < x := hx.1.lt_of_ne fun h ↦ hβ (by rw [← h, AddCircle.coe_zero])
  have hsign := mem_Ioo_of_pushOffHeight hε ⟨hy₀, hy.2⟩
  obtain ⟨c, hc_def⟩ : ∃ c, ε * cos (2 * π * y) = c := ⟨_, rfl⟩
  rw [hc_def] at hc hsign hγ
  rw [mem_iUnion]
  rcases lt_trichotomy c 0 with hneg | rfl | hpos
  · -- `γ` lies to the left of `β`: `x` is in `H` below `1 + c`, or in `B₂` above it.
    have hne : x ≠ 1 + c := fun h ↦ hγ (by rw [h, add_comm, AddCircle.coe_add_period])
    rcases hne.lt_or_gt with hlt | hgt
    · refine ⟨0, _, mk_mem_pushOffBand_zero.2 ?_, rfl⟩
      rw [hc_def, max_eq_right hneg.le, min_eq_left hneg.le]
      exact ⟨⟨hy₀, hy.2⟩, hx₀, hlt⟩
    · refine ⟨3, ?_⟩
      rw [pushOffTorusMk_mk]
      exact mem_torusPushOffRegion_of_lift (a := x) (b := y) (x := x - 1)
        ⟨-1, by push_cast; ring⟩ ⟨0, by simp⟩
        (mk_mem_pushOffBand_three.2 ⟨hsign.2 hneg, by rw [hc_def]; linarith, by linarith [hx.2]⟩)
  · -- `y` lies at a point `θ₀` or `θ₁` of `β ∩ γ`: `x` is in `H`.
    refine ⟨0, _, mk_mem_pushOffBand_zero.2 ?_, rfl⟩
    rw [hc_def, max_self, min_self, add_zero]
    exact ⟨⟨hy₀, hy.2⟩, hx₀, hx.2⟩
  · -- `γ` lies to the right of `β`: `x` is in `Δ` or `Δ'` below `c`, or in `H` above it.
    have hne : x ≠ c := fun h ↦ hγ (by rw [h])
    rcases hne.lt_or_gt with hlt | hgt
    · rcases hsign.1 hpos with hy₁ | hy₁
      · exact ⟨1, _, mk_mem_pushOffBand_one.2 ⟨hy₁, hx₀, hc_def ▸ hlt⟩, rfl⟩
      · exact ⟨2, _, mk_mem_pushOffBand_two.2 ⟨hy₁, hx₀, hc_def ▸ hlt⟩, rfl⟩
    · refine ⟨0, _, mk_mem_pushOffBand_zero.2 ?_, rfl⟩
      rw [hc_def, max_eq_left hpos.le, min_eq_right hpos.le, add_zero]
      exact ⟨⟨hy₀, hy.2⟩, hgt, hx.2⟩

/-- **The regions are the connected components of the complement of the three curves.** For
`0 < ε < 1` and `p` in the region `R_r`, the connected component of `p` in the complement of
`α ∪ β ∪ γ` is `R_r`. -/
theorem connectedComponentIn_eq_torusPushOffRegion (hε : 0 < ε) (hε₁ : ε < 1) {r : Fin 4}
    {p : UnitAddTorus (Fin 2)} (hp : p ∈ torusPushOffRegion ε r) :
    connectedComponentIn (torusPushOffCurves ε)ᶜ p = torusPushOffRegion ε r := by
  rw [← iUnion_torusPushOffRegion hε hε₁]
  exact (isConnected_torusPushOffRegion hε hε₁ r).isPreconnected.connectedComponentIn_iUnion_eq
    (isOpen_torusPushOffRegion ε) (pairwise_disjoint_torusPushOffRegion ε) hp

/-- **The regions are the connected components.** For `0 < ε < 1`, `r ↦ R_r` is a bijection from
`Fin 4` onto the connected components of the complement of `α ∪ β ∪ γ`: the component of `r` has
the carrier `R_r` (`TauCeti.carrierIn_torusPushOffRegionEquiv`), and the component of a point of
`R_r` is that of `r` (`TauCeti.torusPushOffRegionEquiv_symm_mk`). -/
def torusPushOffRegionEquiv (hε : 0 < ε) (hε₁ : ε < 1) :
    Fin 4 ≃ ConnectedComponents ↥(torusPushOffCurves ε)ᶜ :=
  (ConnectedComponents.equivOfIsOpenOfIsConnected (isOpen_torusPushOffRegion ε)
    (pairwise_disjoint_torusPushOffRegion ε) (iUnion_torusPushOffRegion hε hε₁)
    (isConnected_torusPushOffRegion hε hε₁)).symm

/-- The connected component of the complement of `α ∪ β ∪ γ` corresponding to `r` is the region
`R_r`. -/
@[simp]
theorem carrierIn_torusPushOffRegionEquiv (hε : 0 < ε) (hε₁ : ε < 1) (r : Fin 4) :
    (torusPushOffRegionEquiv hε hε₁ r).carrierIn = torusPushOffRegion ε r :=
  ConnectedComponents.carrierIn_equivOfIsOpenOfIsConnected_symm_apply _ _ _ _ r

/-- A point of the region `R_r` lies in the connected component of the complement of
`α ∪ β ∪ γ` corresponding to `r`. -/
theorem torusPushOffRegionEquiv_symm_mk (hε : 0 < ε) (hε₁ : ε < 1) {r : Fin 4}
    (p : ↥(torusPushOffCurves ε)ᶜ) (hp : (p : UnitAddTorus (Fin 2)) ∈ torusPushOffRegion ε r) :
    (torusPushOffRegionEquiv hε hε₁).symm (.mk p) = r :=
  ConnectedComponents.equivOfIsOpenOfIsConnected_mk _ _ _ _ p hp

/-! ### The regions are discs -/

/-- Over a point `y`, every band lies strictly between `min c 0` and `min c 0 + 1`, where
`c = ε cos (2π y)`: a window of length one. -/
private theorem min_lt_and_lt_one_add_min_of_mem_pushOffBand (hε : 0 < ε) (hε₁ : ε < 1)
    {r : Fin 4} {y x : ℝ} (h : (y, x) ∈ pushOffBand ε r) :
    min (ε * cos (2 * π * y)) 0 < x ∧ x < min (ε * cos (2 * π * y)) 0 + 1 := by
  rw [add_comm]
  by_cases hr : r = 0
  · subst hr
    obtain ⟨-, h₀, h₁⟩ := mk_mem_pushOffBand_zero.1 h
    exact ⟨min_le_max.trans_lt h₀, h₁⟩
  · obtain ⟨h₀, h₁⟩ := min_lt_and_lt_max_of_mem_pushOffBand hr h
    exact ⟨h₀, h₁.trans (max_pushOffHeight_lt_one_add_min hε hε₁ y)⟩

/-- For `0 < ε < 1` the map `(y, x) ↦ ([x], [y])` is injective on each band: two points of a band
with a common image have the same `y`, and then both lie in the box
`[min c 0, min c 0 + 1) × [0, 1)` of `TauCeti.UnitAddTorus.injOn_ofProd_Ico_prod_Ico`, after
swapping the coordinates. -/
private theorem injOn_pushOffTorusMk_pushOffBand (hε : 0 < ε) (hε₁ : ε < 1) (r : Fin 4) :
    InjOn pushOffTorusMk (pushOffBand ε r) := by
  rintro ⟨y, x⟩ hp ⟨y', x'⟩ hq h
  have hy : y ∈ pushOffBase r := hp.1
  obtain ⟨rfl, -⟩ := eq_and_exists_int_of_pushOffTorusMk_eq hy hq.1 h
  have hy₀ := pushOffBase_subset r hy
  have hx := min_lt_and_lt_one_add_min_of_mem_pushOffBand hε hε₁ hp
  have hx' := min_lt_and_lt_one_add_min_of_mem_pushOffBand hε hε₁ hq
  have hy₁ : y ∈ Ico (0 : ℝ) (0 + 1) := ⟨hy₀.1.le, by linarith [hy₀.2]⟩
  exact Prod.swap_injective (UnitAddTorus.injOn_ofProd_Ico_prod_Ico _ 0
    ⟨⟨hx.1.le, hx.2⟩, hy₁⟩ ⟨⟨hx'.1.le, hx'.2⟩, hy₁⟩ h)

/-- **The regions of the push-off triple are discs.** For `0 < ε < 1`, each region `R_r` is
homeomorphic to the open unit ball of `ℝ²` for the sup norm. The quotient map to the torus is
injective on its band, the band is homeomorphic to the product of its base interval with `(0, 1)`
by the relative height in each fibre (`TauCeti.regionBetweenHomeomorph`), and that open rectangle
is a bounded convex open set, hence homeomorphic to the ball
(`exists_homeomorph_image_interior_closure_frontier_eq_unitBall`). -/
theorem nonempty_homeomorph_torusPushOffRegion_ball (hε : 0 < ε) (hε₁ : ε < 1) (r : Fin 4) :
    Nonempty (torusPushOffRegion ε r ≃ₜ Metric.ball (0 : ℝ × ℝ) 1) := by
  obtain ⟨a, b, hab, hbase⟩ := exists_pushOffBase_eq_Ioo r
  set s : Set (ℝ × ℝ) := pushOffBase r ×ˢ Ioo (0 : ℝ) 1
  have hopen : IsOpen s := (hbase ▸ isOpen_Ioo).prod isOpen_Ioo
  have hconv : Convex ℝ s := (hbase ▸ convex_Ioo a b).prod (convex_Ioo 0 1)
  have hbdd : Bornology.IsBounded s :=
    (hbase ▸ Metric.isBounded_Ioo a b).prod (Metric.isBounded_Ioo 0 1)
  have hne : (interior s).Nonempty := by
    rw [hopen.interior_eq]
    refine ⟨((a + b) / 2, 1 / 2), ?_, by norm_num, by norm_num⟩
    rw [hbase]
    constructor <;> linarith
  obtain ⟨h, hi, -, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hne
    hbdd
  rw [hopen.interior_eq] at hi
  exact ⟨((isOpenMap_pushOffTorusMk.homeomorphImage continuous_pushOffTorusMk.continuousOn
    (isOpen_pushOffBand ε r) (injOn_pushOffTorusMk_pushOffBand hε hε₁ r)).symm.trans
      (regionBetweenHomeomorph (continuous_pushOffLower ε r).continuousOn
        (continuous_pushOffUpper ε r).continuousOn (pushOffLower_lt_pushOffUpper hε hε₁ r))).trans
      ((h.image s).trans (Homeomorph.setCongr hi))⟩

/-! ### The regions to either side of the arcs -/

namespace HeegaardTripleRegionSystem

/-- The height `ε cos (2π δ)` tends to `ε` as `δ → 0`. -/
private theorem tendsto_pushOffHeight_nhds_zero (ε : ℝ) :
    Tendsto (fun δ : ℝ ↦ ε * cos (2 * π * δ)) (𝓝 0) (𝓝 ε) := by
  have h : Continuous fun δ : ℝ ↦ ε * cos (2 * π * δ) := by fun_prop
  simpa using h.tendsto 0

/-! #### The arcs of `α` -/

/-- **The region to the left of the `α`-arc from `x₀` to `w₀`.** For `0 < t < ε`, the points
`(t, δ)` for a small `δ > 0` lie in the region `alphaLeft x₀ = 1` of `torusPushOffTriple`, the small
triangle `Δ`. -/
theorem eventually_mem_torusPushOffRegion_alphaLeft_inl {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ![(t : UnitAddCircle), (δ : UnitAddCircle)] ∈
      torusPushOffRegion ε (torusPushOffTriple.alphaLeft (.inl ())) := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num),
    mem_nhdsWithin_of_mem_nhds ((tendsto_pushOffHeight_nhds_zero ε).eventually (lt_mem_nhds ht₁))]
    with δ hδ hδc
  rw [torusPushOffTriple_alphaLeft_inl]
  exact mem_torusPushOffRegion_of_lift ⟨0, by simp⟩ ⟨0, by simp⟩
    (mk_mem_pushOffBand_one.2 ⟨hδ, ht₀, hδc⟩)

/-- **The region to the right of the `α`-arc from `x₀` to `w₀`.** For `0 < t < ε`, the points
`(t, δ)` for a small `δ < 0` lie in the region `alphaRight x₀ = 2` of `torusPushOffTriple`, the
triangle `Δ'`. -/
theorem eventually_mem_torusPushOffRegion_alphaRight_inl {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < ε) :
    ∀ᶠ δ : ℝ in 𝓝[<] 0, ![(t : UnitAddCircle), (δ : UnitAddCircle)] ∈
      torusPushOffRegion ε (torusPushOffTriple.alphaRight (.inl ())) := by
  filter_upwards [Ioo_mem_nhdsLT (show -(1 / 4 : ℝ) < 0 by norm_num),
    mem_nhdsWithin_of_mem_nhds ((tendsto_pushOffHeight_nhds_zero ε).eventually (lt_mem_nhds ht₁))]
    with δ hδ hδc
  rw [torusPushOffTriple_alphaRight_inl]
  refine mem_torusPushOffRegion_of_lift (y := δ + 1) ⟨0, by simp⟩ ⟨1, by push_cast; ring⟩
    (mk_mem_pushOffBand_two.2 ⟨⟨by linarith [hδ.1], by linarith [hδ.2]⟩, ht₀, ?_⟩)
  rwa [cos_two_pi_mul_add_one]

/-- **The region to the left of the `α`-arc from `w₀` to `x₀`.** For `0 < ε < t < 1`, the points
`(t, δ)` for a small `δ > 0` lie in the region `alphaLeft w₀ = 0` of `torusPushOffTriple`, the disc
`H`. -/
theorem eventually_mem_torusPushOffRegion_alphaLeft_inr (hε : 0 < ε) {t : ℝ} (ht₀ : ε < t)
    (ht₁ : t < 1) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ![(t : UnitAddCircle), (δ : UnitAddCircle)] ∈
      torusPushOffRegion ε (torusPushOffTriple.alphaLeft (.inr ())) := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
    mem_nhdsWithin_of_mem_nhds ((tendsto_pushOffHeight_nhds_zero ε).eventually (gt_mem_nhds ht₀)),
    mem_nhdsWithin_of_mem_nhds ((tendsto_pushOffHeight_nhds_zero ε).eventually (lt_mem_nhds hε))]
    with δ hδ hδt hδ₀
  rw [torusPushOffTriple_alphaLeft_inr]
  refine mem_torusPushOffRegion_of_lift (x := t) ⟨0, by simp⟩ ⟨0, by simp⟩
    (mk_mem_pushOffBand_zero.2 ⟨hδ, ?_⟩)
  rw [max_eq_left hδ₀.le, min_eq_right hδ₀.le, add_zero]
  exact ⟨hδt, ht₁⟩

/-- **The region to the right of the `α`-arc from `w₀` to `x₀`.** For `0 < ε < t < 1`, the points
`(t, δ)` for a small `δ < 0` lie in the region `alphaRight w₀ = 0` of `torusPushOffTriple`, the
disc `H`. -/
theorem eventually_mem_torusPushOffRegion_alphaRight_inr (hε : 0 < ε) {t : ℝ} (ht₀ : ε < t)
    (ht₁ : t < 1) :
    ∀ᶠ δ : ℝ in 𝓝[<] 0, ![(t : UnitAddCircle), (δ : UnitAddCircle)] ∈
      torusPushOffRegion ε (torusPushOffTriple.alphaRight (.inr ())) := by
  filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num),
    mem_nhdsWithin_of_mem_nhds ((tendsto_pushOffHeight_nhds_zero ε).eventually (gt_mem_nhds ht₀)),
    mem_nhdsWithin_of_mem_nhds ((tendsto_pushOffHeight_nhds_zero ε).eventually (lt_mem_nhds hε))]
    with δ hδ hδt hδ₀
  rw [torusPushOffTriple_alphaRight_inr]
  refine mem_torusPushOffRegion_of_lift (x := t) (y := δ + 1) ⟨0, by simp⟩ ⟨1, by push_cast; ring⟩
    (mk_mem_pushOffBand_zero.2 ⟨⟨by linarith [hδ.1], by linarith [hδ.2]⟩, ?_⟩)
  rw [cos_two_pi_mul_add_one, max_eq_left hδ₀.le, min_eq_right hδ₀.le, add_zero]
  exact ⟨hδt, ht₁⟩

/-! #### The arcs of `β` -/

/-- **The region to the left of the `β`-arc from `x₀` to `θ₀`.** That arc of `β`, oriented by
increasing `y`, covers `0 < y < 1 / 4`. For such `y` and `0 < ε < 1`, the points `(-δ, y)`, pushed
off `β` in its left normal direction `(-1, 0)` by a small `δ > 0`, lie in the region
`betaLeft x₀ = 0` of `torusPushOffTriple`, the disc `H`. -/
theorem eventually_mem_torusPushOffRegion_betaLeft_inl (hε : 0 < ε) (hε₁ : ε < 1) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) (1 / 4)) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ![((-δ : ℝ) : UnitAddCircle), (y : UnitAddCircle)] ∈
      torusPushOffRegion ε (torusPushOffTriple.betaLeft (.inl ())) := by
  have hc := pushOffHeight_pos_of_mem_Ioo_zero hε hy
  have hc₁ := (abs_pushOffHeight_lt_one hε hε₁ y).2
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hc₁)] with δ hδ
  rw [torusPushOffTriple_betaLeft_inl]
  refine mem_torusPushOffRegion_of_lift (x := 1 - δ) ⟨1, by push_cast; ring⟩ ⟨0, by simp⟩
    (mk_mem_pushOffBand_zero.2 ⟨Ioo_subset_Ioo le_rfl (by norm_num) hy, ?_⟩)
  rw [max_eq_left hc.le, min_eq_right hc.le, add_zero]
  exact ⟨by linarith [hδ.2], by linarith [hδ.1]⟩

/-- **The region to the right of the `β`-arc from `x₀` to `θ₀`.** For `0 < y < 1 / 4` and
`0 < ε`, the points `(-δ, y)` for a small `δ < 0`, pushed off `β` in its right normal direction
`(1, 0)`, lie in the region `betaRight x₀ = 1` of `torusPushOffTriple`, the small triangle `Δ`. -/
theorem eventually_mem_torusPushOffRegion_betaRight_inl (hε : 0 < ε) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) (1 / 4)) :
    ∀ᶠ δ : ℝ in 𝓝[<] 0, ![((-δ : ℝ) : UnitAddCircle), (y : UnitAddCircle)] ∈
      torusPushOffRegion ε (torusPushOffTriple.betaRight (.inl ())) := by
  have hc := pushOffHeight_pos_of_mem_Ioo_zero hε hy
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 hc)] with δ hδ
  rw [torusPushOffTriple_betaRight_inl]
  exact mem_torusPushOffRegion_of_lift (x := -δ) ⟨0, by simp⟩ ⟨0, by simp⟩
    (mk_mem_pushOffBand_one.2 ⟨hy, by linarith [hδ.2], by linarith [hδ.1]⟩)

/-- **The region to the left of the `β`-arc from `θ₀` to `θ₁`.** That arc of `β` covers
`1 / 4 < y < 3 / 4`. For such `y` and `0 < ε`, the points `(-δ, y)` for a small `δ > 0` lie in the
region `betaLeft θ₀ = 3` of `torusPushOffTriple`, the bigon `B₂`. -/
theorem eventually_mem_torusPushOffRegion_betaLeft_inr_zero (hε : 0 < ε) {y : ℝ}
    (hy : y ∈ Ioo (1 / 4 : ℝ) (3 / 4)) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ![((-δ : ℝ) : UnitAddCircle), (y : UnitAddCircle)] ∈
      torusPushOffRegion ε (torusPushOffTriple.betaLeft (.inr 0)) := by
  have hc := pushOffHeight_neg hε hy
  filter_upwards [Ioo_mem_nhdsGT (neg_pos.2 hc)] with δ hδ
  rw [torusPushOffTriple_betaLeft_inr_zero]
  exact mem_torusPushOffRegion_of_lift (x := -δ) ⟨0, by simp⟩ ⟨0, by simp⟩
    (mk_mem_pushOffBand_three.2 ⟨hy, by linarith [hδ.2], by linarith [hδ.1]⟩)

/-- **The region to the right of the `β`-arc from `θ₀` to `θ₁`.** For `1 / 4 < y < 3 / 4` and
`0 < ε < 1`, the points `(-δ, y)` for a small `δ < 0` lie in the region `betaRight θ₀ = 0` of
`torusPushOffTriple`, the disc `H`. -/
theorem eventually_mem_torusPushOffRegion_betaRight_inr_zero (hε : 0 < ε) (hε₁ : ε < 1) {y : ℝ}
    (hy : y ∈ Ioo (1 / 4 : ℝ) (3 / 4)) :
    ∀ᶠ δ : ℝ in 𝓝[<] 0, ![((-δ : ℝ) : UnitAddCircle), (y : UnitAddCircle)] ∈
      torusPushOffRegion ε (torusPushOffTriple.betaRight (.inr 0)) := by
  have hc := pushOffHeight_neg hε hy
  have hc₁ := (abs_pushOffHeight_lt_one hε hε₁ y).1
  filter_upwards [Ioo_mem_nhdsLT (show -(1 + ε * cos (2 * π * y)) < 0 by linarith)] with δ hδ
  rw [torusPushOffTriple_betaRight_inr_zero]
  refine mem_torusPushOffRegion_of_lift (x := -δ) ⟨0, by simp⟩ ⟨0, by simp⟩
    (mk_mem_pushOffBand_zero.2 ⟨Ioo_subset_Ioo (by norm_num) (by norm_num) hy, ?_⟩)
  rw [max_eq_right hc.le, min_eq_left hc.le]
  exact ⟨by linarith [hδ.2], by linarith [hδ.1]⟩

/-- **The region to the left of the `β`-arc from `θ₁` to `x₀`.** That arc of `β` covers
`3 / 4 < y < 1`. For such `y` and `0 < ε < 1`, the points `(-δ, y)` for a small `δ > 0` lie in the
region `betaLeft θ₁ = 0` of `torusPushOffTriple`, the disc `H`. -/
theorem eventually_mem_torusPushOffRegion_betaLeft_inr_one (hε : 0 < ε) (hε₁ : ε < 1) {y : ℝ}
    (hy : y ∈ Ioo (3 / 4 : ℝ) 1) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ![((-δ : ℝ) : UnitAddCircle), (y : UnitAddCircle)] ∈
      torusPushOffRegion ε (torusPushOffTriple.betaLeft (.inr 1)) := by
  have hc := pushOffHeight_pos_of_mem_Ioo_one hε hy
  have hc₁ := (abs_pushOffHeight_lt_one hε hε₁ y).2
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hc₁)] with δ hδ
  rw [torusPushOffTriple_betaLeft_inr_one]
  refine mem_torusPushOffRegion_of_lift (x := 1 - δ) ⟨1, by push_cast; ring⟩ ⟨0, by simp⟩
    (mk_mem_pushOffBand_zero.2 ⟨Ioo_subset_Ioo (by norm_num) le_rfl hy, ?_⟩)
  rw [max_eq_left hc.le, min_eq_right hc.le, add_zero]
  exact ⟨by linarith [hδ.2], by linarith [hδ.1]⟩

/-- **The region to the right of the `β`-arc from `θ₁` to `x₀`.** For `3 / 4 < y < 1` and `0 < ε`,
the points `(-δ, y)` for a small `δ < 0` lie in the region `betaRight θ₁ = 2` of
`torusPushOffTriple`, the triangle `Δ'`. -/
theorem eventually_mem_torusPushOffRegion_betaRight_inr_one (hε : 0 < ε) {y : ℝ}
    (hy : y ∈ Ioo (3 / 4 : ℝ) 1) :
    ∀ᶠ δ : ℝ in 𝓝[<] 0, ![((-δ : ℝ) : UnitAddCircle), (y : UnitAddCircle)] ∈
      torusPushOffRegion ε (torusPushOffTriple.betaRight (.inr 1)) := by
  have hc := pushOffHeight_pos_of_mem_Ioo_one hε hy
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 hc)] with δ hδ
  rw [torusPushOffTriple_betaRight_inr_one]
  exact mem_torusPushOffRegion_of_lift (x := -δ) ⟨0, by simp⟩ ⟨0, by simp⟩
    (mk_mem_pushOffBand_two.2 ⟨hy, by linarith [hδ.2], by linarith [hδ.1]⟩)

/-! #### The arcs of `γ` -/

/-- **The region to the left of the `γ`-arc from `w₀` to `θ₀`.** That arc of `γ`, oriented by
increasing `y`, covers `0 < y < 1 / 4`. For such `y` and `0 < ε`, the points `(c - δ, y)` with
`c = ε cos (2π y)`, pushed off `γ` in the direction `(-1, 0)` by a small `δ > 0`, lie in the region
`gammaLeft w₀ = 1` of `torusPushOffTriple`, the small triangle `Δ`. -/
theorem eventually_mem_torusPushOffRegion_gammaLeft_inr (hε : 0 < ε) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) (1 / 4)) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ![((ε * cos (2 * π * y) - δ : ℝ) : UnitAddCircle), (y : UnitAddCircle)] ∈
        torusPushOffRegion ε (torusPushOffTriple.gammaLeft (.inr ())) := by
  have hc := pushOffHeight_pos_of_mem_Ioo_zero hε hy
  filter_upwards [Ioo_mem_nhdsGT hc] with δ hδ
  rw [torusPushOffTriple_gammaLeft_inr]
  exact mem_torusPushOffRegion_of_lift (x := ε * cos (2 * π * y) - δ) ⟨0, by simp⟩ ⟨0, by simp⟩
    (mk_mem_pushOffBand_one.2 ⟨hy, by linarith [hδ.2], by linarith [hδ.1]⟩)

/-- **The region to the right of the `γ`-arc from `w₀` to `θ₀`.** For `0 < y < 1 / 4` and
`0 < ε < 1`, the points `(c - δ, y)` with `c = ε cos (2π y)`, for a small `δ < 0`, lie in the
region `gammaRight w₀ = 0` of `torusPushOffTriple`, the disc `H`. -/
theorem eventually_mem_torusPushOffRegion_gammaRight_inr (hε : 0 < ε) (hε₁ : ε < 1) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) (1 / 4)) :
    ∀ᶠ δ : ℝ in 𝓝[<] 0,
      ![((ε * cos (2 * π * y) - δ : ℝ) : UnitAddCircle), (y : UnitAddCircle)] ∈
        torusPushOffRegion ε (torusPushOffTriple.gammaRight (.inr ())) := by
  have hc := pushOffHeight_pos_of_mem_Ioo_zero hε hy
  have hc₁ := (abs_pushOffHeight_lt_one hε hε₁ y).2
  filter_upwards [Ioo_mem_nhdsLT (show ε * cos (2 * π * y) - 1 < 0 by linarith)] with δ hδ
  rw [torusPushOffTriple_gammaRight_inr]
  refine mem_torusPushOffRegion_of_lift (x := ε * cos (2 * π * y) - δ) ⟨0, by simp⟩ ⟨0, by simp⟩
    (mk_mem_pushOffBand_zero.2 ⟨Ioo_subset_Ioo le_rfl (by norm_num) hy, ?_⟩)
  rw [max_eq_left hc.le, min_eq_right hc.le, add_zero]
  exact ⟨by linarith [hδ.2], by linarith [hδ.1]⟩

/-- **The region to the left of the `γ`-arc from `θ₀` to `θ₁`.** That arc of `γ` covers
`1 / 4 < y < 3 / 4`. For such `y` and `0 < ε < 1`, the points `(c - δ, y)` with
`c = ε cos (2π y)`, for a small `δ > 0`, lie in the region `gammaLeft θ₀ = 0` of
`torusPushOffTriple`, the disc `H`. -/
theorem eventually_mem_torusPushOffRegion_gammaLeft_inl_zero (hε : 0 < ε) (hε₁ : ε < 1) {y : ℝ}
    (hy : y ∈ Ioo (1 / 4 : ℝ) (3 / 4)) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ![((ε * cos (2 * π * y) - δ : ℝ) : UnitAddCircle), (y : UnitAddCircle)] ∈
        torusPushOffRegion ε (torusPushOffTriple.gammaLeft (.inl 0)) := by
  have hc := pushOffHeight_neg hε hy
  have hc₁ := (abs_pushOffHeight_lt_one hε hε₁ y).1
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 + ε * cos (2 * π * y) by linarith)] with δ hδ
  rw [torusPushOffTriple_gammaLeft_inl_zero]
  refine mem_torusPushOffRegion_of_lift (x := ε * cos (2 * π * y) - δ + 1) ⟨1, by push_cast; ring⟩
    ⟨0, by simp⟩ (mk_mem_pushOffBand_zero.2 ⟨Ioo_subset_Ioo (by norm_num) (by norm_num) hy, ?_⟩)
  rw [max_eq_right hc.le, min_eq_left hc.le]
  exact ⟨by linarith [hδ.2], by linarith [hδ.1]⟩

/-- **The region to the right of the `γ`-arc from `θ₀` to `θ₁`.** For `1 / 4 < y < 3 / 4` and
`0 < ε`, the points `(c - δ, y)` with `c = ε cos (2π y)`, for a small `δ < 0`, lie in the region
`gammaRight θ₀ = 3` of `torusPushOffTriple`, the bigon `B₂`. -/
theorem eventually_mem_torusPushOffRegion_gammaRight_inl_zero (hε : 0 < ε) {y : ℝ}
    (hy : y ∈ Ioo (1 / 4 : ℝ) (3 / 4)) :
    ∀ᶠ δ : ℝ in 𝓝[<] 0,
      ![((ε * cos (2 * π * y) - δ : ℝ) : UnitAddCircle), (y : UnitAddCircle)] ∈
        torusPushOffRegion ε (torusPushOffTriple.gammaRight (.inl 0)) := by
  have hc := pushOffHeight_neg hε hy
  filter_upwards [Ioo_mem_nhdsLT hc] with δ hδ
  rw [torusPushOffTriple_gammaRight_inl_zero]
  exact mem_torusPushOffRegion_of_lift (x := ε * cos (2 * π * y) - δ) ⟨0, by simp⟩ ⟨0, by simp⟩
    (mk_mem_pushOffBand_three.2 ⟨hy, by linarith [hδ.2], by linarith [hδ.1]⟩)

/-- **The region to the left of the `γ`-arc from `θ₁` to `w₀`.** That arc of `γ` covers
`3 / 4 < y < 1`. For such `y` and `0 < ε`, the points `(c - δ, y)` with `c = ε cos (2π y)`, for a
small `δ > 0`, lie in the region `gammaLeft θ₁ = 2` of `torusPushOffTriple`, the triangle `Δ'`. -/
theorem eventually_mem_torusPushOffRegion_gammaLeft_inl_one (hε : 0 < ε) {y : ℝ}
    (hy : y ∈ Ioo (3 / 4 : ℝ) 1) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ![((ε * cos (2 * π * y) - δ : ℝ) : UnitAddCircle), (y : UnitAddCircle)] ∈
        torusPushOffRegion ε (torusPushOffTriple.gammaLeft (.inl 1)) := by
  have hc := pushOffHeight_pos_of_mem_Ioo_one hε hy
  filter_upwards [Ioo_mem_nhdsGT hc] with δ hδ
  rw [torusPushOffTriple_gammaLeft_inl_one]
  exact mem_torusPushOffRegion_of_lift (x := ε * cos (2 * π * y) - δ) ⟨0, by simp⟩ ⟨0, by simp⟩
    (mk_mem_pushOffBand_two.2 ⟨hy, by linarith [hδ.2], by linarith [hδ.1]⟩)

/-- **The region to the right of the `γ`-arc from `θ₁` to `w₀`.** For `3 / 4 < y < 1` and
`0 < ε < 1`, the points `(c - δ, y)` with `c = ε cos (2π y)`, for a small `δ < 0`, lie in the
region `gammaRight θ₁ = 0` of `torusPushOffTriple`, the disc `H`. -/
theorem eventually_mem_torusPushOffRegion_gammaRight_inl_one (hε : 0 < ε) (hε₁ : ε < 1) {y : ℝ}
    (hy : y ∈ Ioo (3 / 4 : ℝ) 1) :
    ∀ᶠ δ : ℝ in 𝓝[<] 0,
      ![((ε * cos (2 * π * y) - δ : ℝ) : UnitAddCircle), (y : UnitAddCircle)] ∈
        torusPushOffRegion ε (torusPushOffTriple.gammaRight (.inl 1)) := by
  have hc := pushOffHeight_pos_of_mem_Ioo_one hε hy
  have hc₁ := (abs_pushOffHeight_lt_one hε hε₁ y).2
  filter_upwards [Ioo_mem_nhdsLT (show ε * cos (2 * π * y) - 1 < 0 by linarith)] with δ hδ
  rw [torusPushOffTriple_gammaRight_inl_one]
  refine mem_torusPushOffRegion_of_lift (x := ε * cos (2 * π * y) - δ) ⟨0, by simp⟩ ⟨0, by simp⟩
    (mk_mem_pushOffBand_zero.2 ⟨Ioo_subset_Ioo (by norm_num) le_rfl hy, ?_⟩)
  rw [max_eq_left hc.le, min_eq_right hc.le, add_zero]
  exact ⟨by linarith [hδ.2], by linarith [hδ.1]⟩

end HeegaardTripleRegionSystem

end TauCeti
