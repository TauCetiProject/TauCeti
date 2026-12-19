/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Triple.TwoHandle.Basic
public import TauCeti.Topology.ConnectedComponents
public import TauCeti.Topology.Instances.AddCircle.StraightCircle
public import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.PathConnected
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Algebra.AddCircle
import TauCeti.Topology.Algebra.Order.Ring
import TauCeti.Topology.Homeomorph.SetCongr
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus
import TauCeti.Topology.Maps.IsOpenMap
import Mathlib.Tactic.FinCases

/-!
# The regions of the two-handle triple on the torus

Fix `p ≥ 1`. On the torus `T² = ℝ² / ℤ²` let `α` be the line `y = 0`, `β` the line `x = -1 / (2p)`
and `γ` the closed curve `t ↦ (t, -p t)`, the straight circle of direction `(1, -p)`
(`TauCeti.twoHandleTorusCurves`). This is the genus-one triple diagram of the cobordism given by
attaching a two-handle to `S³ × [0, 1]` along an unknot of framing `-p`, whose incidence data,
triangle domains and grading shifts are `TauCeti.HeegaardTripleRegionSystem.twoHandleTriple p`.
This file identifies the regions of that incidence data with the complementary regions of the
three curves on the torus.

**The equations of the curves.** A point `[v]` of the torus, `v ∈ ℝ²`, lies on `α` exactly when
`v₁ ∈ ℤ`, on `β` exactly when `v₀ + 1 / (2p) ∈ ℤ`, and on `γ` exactly when `p v₀ + v₁ ∈ ℤ`
(`TauCeti.coe_mem_twoHandleTorusCurves_iff`). Cutting the torus along `α` and `β` leaves the open
rectangle `-1 / (2p) < v₀ < 1 - 1 / (2p)`, `0 < v₁ < 1`, on which the quotient map `ℝ² → T²` is
injective, and on this rectangle `p v₀ + v₁` takes the values in `(-1 / 2, p + 1 / 2)`. So the
lines `p v₀ + v₁ = n`, `0 ≤ n ≤ p`, cut it into `p + 2` convex pieces.

**The regions.** For `r : Fin (p + 2)`, `TauCeti.twoHandleTorusRegion p r` is the image of the
piece `r - 1 < p v₀ + v₁ < r` of the rectangle. The region `0` is the triangle with corners
`x = (-1 / (2p), 0)`, `w₀ = (0, 0)` and `y = (-1 / (2p), 1 / 2)`, the region `p + 1` the triangle
with corners `w_{p-1}`, `x` and `y` near the opposite corner of the rectangle, and the regions
`1, …, p` are the strips between consecutive arcs of `γ`. These `p + 2` sets are open
(`TauCeti.isOpen_twoHandleTorusRegion`), connected (`TauCeti.isConnected_twoHandleTorusRegion`),
pairwise disjoint (`TauCeti.pairwise_disjoint_twoHandleTorusRegion`) and cover the complement of
`α ∪ β ∪ γ` exactly (`TauCeti.iUnion_twoHandleTorusRegion`). So they are its connected components
(`TauCeti.connectedComponentIn_eq_twoHandleTorusRegion`), and `r ↦ R_r` is a bijection from
`Fin (p + 2)` onto the components (`TauCeti.twoHandleTorusRegionEquiv`). Each region is the
homeomorphic image of a bounded convex open set of `ℝ²`, so it is an open disc
(`TauCeti.nonempty_homeomorph_twoHandleTorusRegion_ball`). This is the topology behind the Euler
measure assigned to every region of `twoHandleTriple p`, all of whose regions are discs.

**Incidences.** The labels of `twoHandleTriple p` are those of the torus. Along `α`, oriented by
increasing `x`, the points are `x, w_0, …, w_{p-1}` with `w_m = (m / p, 0)`, and the left normal of
`α` is `(0, 1)`: the points `(t, ε)` for a small `ε > 0` and `t` on the arc of `α` starting at a
point `a` lie in the region `alphaLeft a`, and for a small `ε < 0` in the region `alphaRight a`
(`TauCeti.HeegaardTripleRegionSystem.eventually_mem_twoHandleTorusRegion_alphaLeft_inl` and its
three companions for `α`). Along `γ`, oriented by increasing `t`, the points are
`y, w_0, …, w_{p-1}`, with `y` at `t = -1 / (2p)` and `w_m` at `t = m / p`, and its left normal is
`(p, 1)`. Along `β`, oriented by decreasing `y`, the arc from `x` covers `-1 / 2 < y < 0` and the
arc from `y` covers `0 < y < 1 / 2`, and its left normal is `(1, 0)`. The left normal of a direction
`u` is its rotation `(-u₁, u₀)` by a quarter turn, for the standard orientation of the torus. The
basepoint region `1` of `twoHandleTriple p` is the strip `0 < p v₀ + v₁ < 1` between the first two
arcs of `γ`.

## Main definitions

* `TauCeti.twoHandleTorusCurves`: the union `α ∪ β ∪ γ` of the three curves on the torus.
* `TauCeti.twoHandleTorusRegion`: the region `R_r` of the triple.
* `TauCeti.twoHandleTorusRegionEquiv`: `Fin (p + 2)` is the set of connected components of the
  complement of `α ∪ β ∪ γ`.

## Main results

* `TauCeti.iUnion_twoHandleTorusRegion`, `TauCeti.pairwise_disjoint_twoHandleTorusRegion`: the
  regions partition the complement of `α ∪ β ∪ γ`.
* `TauCeti.connectedComponentIn_eq_twoHandleTorusRegion`: the regions are the connected components
  of the complement of `α ∪ β ∪ γ`.
* `TauCeti.nonempty_homeomorph_twoHandleTorusRegion_ball`: every region is an open disc.
* `TauCeti.HeegaardTripleRegionSystem.eventually_mem_twoHandleTorusRegion_alphaLeft_inl` and its
  eleven companions: the regions of `twoHandleTriple p` to either side of its arcs are those of the
  torus.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic triangles and invariants for smooth four-manifolds*,
  Adv. Math. **202** (2006), [arXiv:math/0110169](https://arxiv.org/abs/math/0110169), §7 (the
  genus-one triple of a two-handle cobordism, used to fix the absolute grading).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.1 (pointed Heegaard diagrams and
  their regions).

The construction and the sequence of results follow those of the lens-space analogue
`TauCeti.LowDimTopology.Heegaard.LensSpace.TorusRegion`.
-/

public section

noncomputable section

open Filter Function Set Topology

namespace TauCeti

variable (p : ℕ)

/-- **The three curves of the two-handle triple on the torus.** The union of `α`, the straight
circle `y = 0` of direction `(1, 0)`, `β`, the circle `x = -1 / (2p)`, and `γ`, the straight circle
`t ↦ (t, -p t)` of direction `(1, -p)`, on the torus `T² = ℝ² / ℤ²`. -/
def twoHandleTorusCurves : Set (UnitAddTorus (Fin 2)) :=
  range (straightCircleHom UnitAddCircle ![1, 0]) ∪
    {x | x 0 = ((-(2 * p : ℝ)⁻¹ : ℝ) : UnitAddCircle)} ∪
    range (straightCircleHom UnitAddCircle ![1, -(p : ℤ)])

/-- The open piece `r - 1 < p v₀ + v₁ < r` of the rectangle `-1 / (2p) < v₀ < 1 - 1 / (2p)`,
`0 < v₁ < 1` of `ℝ²`. -/
private def twoHandleCell (r : ℕ) : Set (Fin 2 → ℝ) :=
  (fun v ↦ v 0) ⁻¹' Ioo (-(2 * p : ℝ)⁻¹) (1 - (2 * p : ℝ)⁻¹) ∩ (fun v ↦ v 1) ⁻¹' Ioo 0 1 ∩
    (fun v ↦ p * v 0 + v 1) ⁻¹' Ioo ((r : ℝ) - 1) r

/-- **The regions of the two-handle triple on the torus.** For `r : Fin (p + 2)`, the image `R_r`
in the torus `T² = ℝ² / ℤ²` of the open piece `r - 1 < p v₀ + v₁ < r` of the rectangle
`-1 / (2p) < v₀ < 1 - 1 / (2p)`, `0 < v₁ < 1`. For `p ≥ 1` these are the connected components of
the complement of the three curves `α`, `β` and `γ` (`TauCeti.twoHandleTorusRegionEquiv`). -/
def twoHandleTorusRegion (r : Fin (p + 2)) : Set (UnitAddTorus (Fin 2)) :=
  (fun v : Fin 2 → ℝ ↦ fun i ↦ (v i : UnitAddCircle)) '' twoHandleCell p r

variable {p}

private theorem mem_twoHandleCell_iff {r : ℕ} {v : Fin 2 → ℝ} :
    v ∈ twoHandleCell p r ↔ (-(2 * p : ℝ)⁻¹ < v 0 ∧ v 0 < 1 - (2 * p : ℝ)⁻¹) ∧
      (0 < v 1 ∧ v 1 < 1) ∧ ((r : ℝ) - 1 < p * v 0 + v 1 ∧ p * v 0 + v 1 < r) := by
  simp only [twoHandleCell, mem_inter_iff, mem_preimage, mem_Ioo, and_assoc]

/-- A point lies in the region `R_r` exactly when it has a lift `v ∈ ℝ²` with
`-1 / (2p) < v₀ < 1 - 1 / (2p)`, `0 < v₁ < 1` and `r - 1 < p v₀ + v₁ < r`. -/
theorem mem_twoHandleTorusRegion_iff {r : Fin (p + 2)} {x : UnitAddTorus (Fin 2)} :
    x ∈ twoHandleTorusRegion p r ↔
      ∃ v : Fin 2 → ℝ, (fun i ↦ (v i : UnitAddCircle)) = x ∧
        -(2 * p : ℝ)⁻¹ < v 0 ∧ v 0 < 1 - (2 * p : ℝ)⁻¹ ∧ 0 < v 1 ∧ v 1 < 1 ∧
        (r : ℝ) - 1 < p * v 0 + v 1 ∧ p * v 0 + v 1 < r := by
  simp only [twoHandleTorusRegion, mem_image, mem_twoHandleCell_iff]
  exact exists_congr fun v ↦ by tauto

/-- **A criterion for membership in `R_r`.** The image of a point `v ∈ ℝ²` lies in `R_r` when
some integer translate `w = v + n` satisfies `-1 / (2p) < w₀ < 1 - 1 / (2p)`, `0 < w₁ < 1` and
`r - 1 < p w₀ + w₁ < r`. -/
theorem coe_mem_twoHandleTorusRegion {v : Fin 2 → ℝ} (n : Fin 2 → ℤ) {r : Fin (p + 2)}
    (h₀ : -(2 * p : ℝ)⁻¹ < v 0 + n 0) (h₁ : v 0 + n 0 < 1 - (2 * p : ℝ)⁻¹)
    (h₂ : 0 < v 1 + n 1) (h₃ : v 1 + n 1 < 1)
    (h₄ : (r : ℝ) - 1 < p * (v 0 + n 0) + (v 1 + n 1))
    (h₅ : p * (v 0 + n 0) + (v 1 + n 1) < r) :
    (fun i ↦ (v i : UnitAddCircle)) ∈ twoHandleTorusRegion p r :=
  ⟨v + fun i ↦ (n i : ℝ), mem_twoHandleCell_iff.2 ⟨⟨h₀, h₁⟩, ⟨h₂, h₃⟩, h₄, h₅⟩,
    (UnitAddTorus.coe_eq_coe_iff.2 ⟨n, rfl⟩).symm⟩

/-- For `p ≥ 1` the real number `p` is positive. -/
private theorem natCast_pos [NeZero p] : (0 : ℝ) < p :=
  Nat.cast_pos.2 (NeZero.pos p)

/-- `p` times the offset `1 / (2p)` of `β` is `1 / 2`. -/
private theorem natCast_mul_inv_two_mul [NeZero p] : (p : ℝ) * (2 * p : ℝ)⁻¹ = 1 / 2 := by
  have := (natCast_pos (p := p)).ne'
  field_simp

/-- `p` times the offset `1 / (2p)` of `β` is at most `1 / 2`, also for `p = 0`. -/
private theorem natCast_mul_inv_two_mul_le (p : ℕ) : (p : ℝ) * (2 * p : ℝ)⁻¹ ≤ 1 / 2 := by
  rcases p.eq_zero_or_pos with rfl | hp
  · norm_num
  · have:= NeZero.of_pos hp
    rw [natCast_mul_inv_two_mul]

/-- An arc `-1 / (2p) < t < 0` is nonempty only for `p ≠ 0`. -/
private theorem neZero_of_neg_inv_two_mul_lt {t : ℝ} (ht₀ : -(2 * p : ℝ)⁻¹ < t) (ht₁ : t < 0) :
    NeZero p :=
  ⟨by rintro rfl; norm_num at ht₀; linarith⟩

/-- The offset `1 / (2p)` of `β` is at most `1 / 2`. -/
private theorem inv_two_mul_le_half [NeZero p] : (2 * p : ℝ)⁻¹ ≤ 1 / 2 := by
  have h1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (NeZero.pos p)
  rw [one_div]
  exact inv_anti₀ two_pos (by linarith)

/-- Each region `R_r` is nonempty: it contains the image of
`((r p - 1) / (p (p + 2)), (2 r + 1) / (2 (p + 2)))`, at which `p v₀ + v₁ = r - v₁`. -/
theorem twoHandleTorusRegion_nonempty [NeZero p] (r : Fin (p + 2)) :
    (twoHandleTorusRegion p r).Nonempty := by
  have hp := natCast_pos (p := p)
  have hr : (r : ℝ) ≤ p + 1 := by exact_mod_cast Nat.le_of_lt_succ r.isLt
  have h1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (NeZero.pos p)
  set y : ℝ := (2 * r + 1) / (2 * (p + 2)) with hy
  have hy₀ : 0 < y := by positivity
  have hy₁ : y < 1 := by rw [hy, div_lt_one (by positivity)]; linarith
  have hpx : (p : ℝ) * ((r - 2 * y) / p) = r - 2 * y := by field_simp
  -- The first coordinate `(r - 2 y) / p` lies strictly between `-1 / (2p)` and `1 - 1 / (2p)`.
  have hry : -(1 / 2 : ℝ) < r - 2 * y ∧ r - 2 * y < p - 1 / 2 := by
    rw [hy]
    constructor <;> rw [← sub_pos] <;> field_simp <;> nlinarith
  refine ⟨_, ![(r - 2 * y) / p, y], ?_, rfl⟩
  simp only [mem_twoHandleCell_iff, Matrix.cons_val_zero, Matrix.cons_val_one, hpx]
  have hpc : (2 * p : ℝ)⁻¹ * p = 1 / 2 := by rw [mul_comm, natCast_mul_inv_two_mul]
  refine ⟨⟨?_, ?_⟩, ⟨hy₀, hy₁⟩, by linarith, by linarith⟩
  · rw [lt_div_iff₀ hp]
    linarith
  · rw [div_lt_iff₀ hp]
    linarith

/-- The pieces of the rectangle are open. -/
private theorem isOpen_twoHandleCell (r : ℕ) : IsOpen (twoHandleCell p r) := by
  have h₀ : Continuous fun v : Fin 2 → ℝ ↦ v 0 := continuous_apply 0
  have h₁ : Continuous fun v : Fin 2 → ℝ ↦ v 1 := continuous_apply 1
  exact ((isOpen_Ioo.preimage h₀).inter (isOpen_Ioo.preimage h₁)).inter
    (isOpen_Ioo.preimage ((continuous_const.mul h₀).add h₁))

/-- The regions are open: each is the image of an open set under the open quotient map
`ℝ² → T²`. -/
theorem isOpen_twoHandleTorusRegion (r : Fin (p + 2)) : IsOpen (twoHandleTorusRegion p r) :=
  UnitAddTorus.isOpenQuotientMap_coe.isOpenMap _ (isOpen_twoHandleCell _)

/-- The pieces of the rectangle are convex. -/
private theorem convex_twoHandleCell (r : ℕ) : Convex ℝ (twoHandleCell p r) := by
  refine ((convex_Ioo _ _).linear_preimage (LinearMap.proj 0)).inter
    ((convex_Ioo _ _).linear_preimage (LinearMap.proj 1)) |>.inter ?_
  exact (convex_Ioo _ _).linear_preimage
    ((p : ℝ) • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 + LinearMap.proj 1)

/-- The regions are preconnected: each is the image of a convex set. -/
theorem isPreconnected_twoHandleTorusRegion (r : Fin (p + 2)) :
    IsPreconnected (twoHandleTorusRegion p r) :=
  (convex_twoHandleCell (p := p) r).isPreconnected.image _
    UnitAddTorus.isOpenQuotientMap_coe.continuous.continuousOn

/-- The regions are connected: each is the image of a nonempty convex set. -/
theorem isConnected_twoHandleTorusRegion [NeZero p] (r : Fin (p + 2)) :
    IsConnected (twoHandleTorusRegion p r) :=
  ⟨twoHandleTorusRegion_nonempty r, isPreconnected_twoHandleTorusRegion r⟩

/-- The quotient map `ℝ² → T²` is injective on the rectangle `-1 / (2p) < v₀ < 1 - 1 / (2p)`,
`0 < v₁ < 1`, whose sides have length one: two lifts of a common point differ by an integer
vector, which must vanish. -/
private theorem eq_of_coe_eq {r s : ℕ} {v w : Fin 2 → ℝ} (hv : v ∈ twoHandleCell p r)
    (hw : w ∈ twoHandleCell p s)
    (h : (fun i ↦ (v i : UnitAddCircle)) = fun i ↦ (w i : UnitAddCircle)) : v = w := by
  obtain ⟨n, rfl⟩ := UnitAddTorus.coe_eq_coe_iff.1 h
  rw [mem_twoHandleCell_iff] at hv hw
  simp only [Pi.add_apply] at hw
  have hn₀ : n 0 = 0 := Int.abs_lt_one_iff.1 <| by
    exact_mod_cast (abs_lt.2 ⟨by linarith, by linarith⟩ : |(n 0 : ℝ)| < 1)
  have hn₁ : n 1 = 0 := Int.abs_lt_one_iff.1 <| by
    exact_mod_cast (abs_lt.2 ⟨by linarith, by linarith⟩ : |(n 1 : ℝ)| < 1)
  ext i
  fin_cases i <;> simp [hn₀, hn₁]

/-- The quotient map `ℝ² → T²` is injective on each piece of the rectangle. -/
private theorem injOn_coe_twoHandleCell (r : ℕ) :
    InjOn (fun v : Fin 2 → ℝ ↦ fun i ↦ (v i : UnitAddCircle)) (twoHandleCell p r) :=
  fun _ hv _ hw h ↦ eq_of_coe_eq hv hw h

/-- **The regions are pairwise disjoint.** The quotient map is injective on the rectangle, and
the pieces `r - 1 < p v₀ + v₁ < r` of distinct `r` are disjoint. -/
theorem pairwise_disjoint_twoHandleTorusRegion :
    Pairwise (Disjoint on (twoHandleTorusRegion p)) := by
  intro j k hjk
  refine Set.disjoint_left.2 fun x hj hk ↦ hjk ?_
  obtain ⟨v, hv, rfl⟩ := hj
  obtain ⟨w, hw, hvw⟩ := hk
  obtain rfl := eq_of_coe_eq hv hw hvw.symm
  rw [mem_twoHandleCell_iff] at hv hw
  have h₁ : (j : ℕ) < k + 1 := by exact_mod_cast (show (j : ℝ) < k + 1 by linarith)
  have h₂ : (k : ℕ) < j + 1 := by exact_mod_cast (show (k : ℝ) < j + 1 by linarith)
  exact Fin.ext (by omega)

/-- **The equations of the three curves.** The image `[v]` in the torus of `v ∈ ℝ²` lies on
`α ∪ β ∪ γ` exactly when `v₁`, `v₀ + 1 / (2p)` or `p v₀ + v₁` is an integer. -/
theorem coe_mem_twoHandleTorusCurves_iff (v : Fin 2 → ℝ) :
    (fun i ↦ (v i : UnitAddCircle)) ∈ twoHandleTorusCurves p ↔
      (∃ n : ℤ, (n : ℝ) = v 1) ∨ (∃ n : ℤ, (n : ℝ) = v 0 + (2 * p : ℝ)⁻¹) ∨
        ∃ n : ℤ, (n : ℝ) = p * v 0 + v 1 := by
  simp only [twoHandleTorusCurves, mem_union, mem_ofPred_eq, or_assoc]
  refine or_congr ?_ (or_congr ?_ ?_)
  · rw [← AddMonoidHom.coe_range, SetLike.mem_coe,
      coe_mem_straightCircle_iff (by simp [isCoprime_one_left])]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, zero_smul, one_smul, zero_sub,
      zsmul_eq_mul, mul_one]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨-n, by rw [Int.cast_neg, hn, neg_neg]⟩,
      fun ⟨n, hn⟩ ↦ ⟨-n, by rw [Int.cast_neg, hn]⟩⟩
  · rw [AddCircle.coe_eq_coe_iff_exists_zsmul]
    simp only [zsmul_eq_mul, mul_one, sub_neg_eq_add]
  · rw [← AddMonoidHom.coe_range, SetLike.mem_coe,
      coe_mem_straightCircle_iff (by simp [isCoprime_one_left])]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, one_smul, zsmul_eq_mul, Int.cast_neg,
      Int.cast_natCast, neg_mul]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨-n, by push_cast; linarith⟩, fun ⟨n, hn⟩ ↦ ⟨-n, by push_cast; linarith⟩⟩

/-- A point of a region `R_r` lies off the three curves: `v₁`, `v₀ + 1 / (2p)` and `p v₀ + v₁`
lie strictly between consecutive integers. -/
private theorem notMem_twoHandleTorusCurves_of_mem {r : Fin (p + 2)} {x : UnitAddTorus (Fin 2)}
    (hr : x ∈ twoHandleTorusRegion p r) : x ∉ twoHandleTorusCurves p := by
  obtain ⟨v, hv, rfl⟩ := hr
  rw [mem_twoHandleCell_iff] at hv
  rw [coe_mem_twoHandleTorusCurves_iff]
  rintro (⟨n, hn⟩ | ⟨n, hn⟩ | ⟨n, hn⟩)
  · exact ne_intCast_of_mem_Ioo_zero_one ⟨hv.2.1.1, hv.2.1.2⟩ n hn.symm
  · exact ne_intCast_of_mem_Ioo_zero_one ⟨by linarith, by linarith⟩ n hn.symm
  · -- `p v₀ + v₁ - (r - 1)` lies in `(0, 1)`.
    exact ne_intCast_of_mem_Ioo_zero_one (δ := p * v 0 + v 1 - ((r : ℕ) - 1 : ℤ))
      ⟨by push_cast; linarith, by push_cast; linarith⟩ (n - ((r : ℕ) - 1))
      (by push_cast; linarith)

/-- A point off the three curves lies in some region `R_r`. -/
private theorem exists_mem_twoHandleTorusRegion_of_notMem {x : UnitAddTorus (Fin 2)}
    (hx : x ∉ twoHandleTorusCurves p) : ∃ r, x ∈ twoHandleTorusRegion p r := by
  -- Lift `x` to `w` with `-1 / (2p) ≤ w₀ < 1 - 1 / (2p)` and `0 ≤ w₁ < 1`; off the curves the
  -- inequalities are strict and `p w₀ + w₁` is not an integer, so `r = ⌊p w₀ + w₁⌋ + 1`.
  obtain ⟨v, rfl⟩ := UnitAddTorus.surjective_coe x
  beta_reduce at hx ⊢
  set c : ℝ := (2 * p : ℝ)⁻¹
  set w : Fin 2 → ℝ := ![Int.fract (v 0 + c) - c, Int.fract (v 1)]
  have hw : (fun i ↦ (w i : UnitAddCircle)) = fun i ↦ (v i : UnitAddCircle) :=
    UnitAddTorus.coe_eq_coe_iff.2 ⟨![⌊v 0 + c⌋, ⌊v 1⌋], by
      ext i
      fin_cases i
      · simp only [w, Fin.zero_eta, Pi.add_apply, Matrix.cons_val_zero]
        linarith [Int.fract_add_floor (v 0 + c)]
      · simp [w, Int.fract_add_floor]⟩
  rw [← hw, coe_mem_twoHandleTorusCurves_iff] at hx
  rw [← hw]
  have hw₀ : 0 < w 0 + c := by
    have h := (Int.fract_nonneg (v 0 + c)).lt_of_ne' fun h ↦
      hx (.inr (.inl ⟨0, by simp only [w, c, Matrix.cons_val_zero, h, Int.cast_zero]; ring⟩))
    simpa [w] using h
  have hw₀' : w 0 + c < 1 := by simpa [w] using Int.fract_lt_one (v 0 + c)
  have hw₁ : 0 < w 1 := (Int.fract_nonneg (v 1)).lt_of_ne' fun h ↦
    hx (.inl ⟨0, by simp [w, h]⟩)
  have hw₁' : w 1 < 1 := Int.fract_lt_one (v 1)
  set s := (p : ℝ) * w 0 + w 1
  -- `-1 / 2 ≤ -p c ≤ p w₀ ≤ p - p c ≤ p`, so `-1 < s < p + 1` and `-1 ≤ ⌊s⌋ ≤ p`.
  have hpc := natCast_mul_inv_two_mul_le p
  have h₁ : 0 ≤ (p : ℝ) * (w 0 + c) := mul_nonneg p.cast_nonneg hw₀.le
  have h₂ : 0 ≤ (p : ℝ) * (1 - (w 0 + c)) := mul_nonneg p.cast_nonneg (sub_nonneg.2 hw₀'.le)
  have hc : 0 ≤ (p : ℝ) * c := mul_nonneg p.cast_nonneg (by positivity)
  have hne : (⌊s⌋ : ℝ) ≠ s := fun h ↦ hx (.inr (.inr ⟨_, h⟩))
  have hfl₀ : (-1 : ℤ) ≤ ⌊s⌋ := Int.le_floor.2 (by push_cast; linarith)
  have hfl₁ : ⌊s⌋ ≤ p := Int.floor_le_iff.2 (by push_cast; linarith)
  refine ⟨⟨(⌊s⌋ + 1).toNat, by omega⟩, w, ?_, rfl⟩
  have hr : (((⌊s⌋ + 1).toNat : ℕ) : ℝ) = ⌊s⌋ + 1 := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    ring
  rw [mem_twoHandleCell_iff, Fin.val_mk, hr]
  exact ⟨⟨by linarith, by linarith⟩, ⟨hw₁, hw₁'⟩,
    by linarith [(Int.floor_le s).lt_of_ne hne], Int.lt_floor_add_one s⟩

/-- **The regions cover the complement of the three curves.** The union of the regions `R_r` is
the complement of `α ∪ β ∪ γ`. -/
theorem iUnion_twoHandleTorusRegion :
    ⋃ r, twoHandleTorusRegion p r = (twoHandleTorusCurves p)ᶜ := by
  ext x
  simp only [mem_iUnion, mem_compl_iff]
  exact ⟨fun ⟨_, hr⟩ ↦ notMem_twoHandleTorusCurves_of_mem hr,
    exists_mem_twoHandleTorusRegion_of_notMem⟩

/-- **The regions are the connected components of the complement of the three curves.** For
`x` in the region `R_r`, the connected component of `x` in the complement of
`α ∪ β ∪ γ` is `R_r`. -/
theorem connectedComponentIn_eq_twoHandleTorusRegion {r : Fin (p + 2)}
    {x : UnitAddTorus (Fin 2)} (hx : x ∈ twoHandleTorusRegion p r) :
    connectedComponentIn (twoHandleTorusCurves p)ᶜ x = twoHandleTorusRegion p r := by
  rw [← iUnion_twoHandleTorusRegion]
  exact (isPreconnected_twoHandleTorusRegion r).connectedComponentIn_iUnion_eq
    isOpen_twoHandleTorusRegion pairwise_disjoint_twoHandleTorusRegion hx

/-- **The regions are the connected components.** For `p ≥ 1`, `r ↦ R_r` is a bijection from
`Fin (p + 2)` onto the connected components of the complement of `α ∪ β ∪ γ`: the component of `r`
has the carrier `R_r` (`TauCeti.carrierIn_twoHandleTorusRegionEquiv`), and the component of a
point of `R_r` is that of `r` (`TauCeti.twoHandleTorusRegionEquiv_symm_mk`). -/
def twoHandleTorusRegionEquiv [NeZero p] :
    Fin (p + 2) ≃ ConnectedComponents ↥(twoHandleTorusCurves p)ᶜ :=
  (ConnectedComponents.equivOfIsOpenOfIsConnected isOpen_twoHandleTorusRegion
    pairwise_disjoint_twoHandleTorusRegion iUnion_twoHandleTorusRegion
    isConnected_twoHandleTorusRegion).symm

/-- The connected component of the complement of `α ∪ β ∪ γ` corresponding to `r` is the region
`R_r`. -/
@[simp]
theorem carrierIn_twoHandleTorusRegionEquiv [NeZero p] (r : Fin (p + 2)) :
    (twoHandleTorusRegionEquiv r).carrierIn = twoHandleTorusRegion p r :=
  ConnectedComponents.carrierIn_equivOfIsOpenOfIsConnected_symm_apply _ _ _ _ r

/-- A point of the region `R_r` lies in the connected component of the complement of
`α ∪ β ∪ γ` corresponding to `r`. -/
theorem twoHandleTorusRegionEquiv_symm_mk [NeZero p] {r : Fin (p + 2)}
    (x : ↥(twoHandleTorusCurves p)ᶜ) (hx : (x : UnitAddTorus (Fin 2)) ∈ twoHandleTorusRegion p r) :
    twoHandleTorusRegionEquiv.symm (.mk x) = r :=
  ConnectedComponents.equivOfIsOpenOfIsConnected_mk _ _ _ _ x hx

/-! ### The regions are discs -/

/-- The pieces of the rectangle are bounded. -/
private theorem isBounded_twoHandleCell (r : ℕ) : Bornology.IsBounded (twoHandleCell p r) := by
  refine (Metric.isBounded_Icc (fun _ ↦ -(2 * p : ℝ)⁻¹ - 1 : Fin 2 → ℝ) fun _ ↦ 1).subset
    fun v hv ↦ ?_
  obtain ⟨⟨hv₀, hv₁⟩, ⟨hv₂, hv₃⟩, -⟩ := mem_twoHandleCell_iff.1 hv
  have hc : 0 ≤ (2 * p : ℝ)⁻¹ := by positivity
  rw [mem_Icc, Pi.le_def, Pi.le_def, Fin.forall_fin_two, Fin.forall_fin_two]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- **The regions of the two-handle triple are discs.** For `p ≥ 1`, each region `R_r` is
homeomorphic to the open unit ball of `ℝ²` for the sup norm: its piece of the rectangle is a
bounded convex open set, hence homeomorphic to that ball
(`exists_homeomorph_image_interior_closure_frontier_eq_unitBall`), and the quotient map to the
torus is injective on it. -/
theorem nonempty_homeomorph_twoHandleTorusRegion_ball [NeZero p] (r : Fin (p + 2)) :
    Nonempty (twoHandleTorusRegion p r ≃ₜ Metric.ball (0 : Fin 2 → ℝ) 1) := by
  have hopen := isOpen_twoHandleCell (p := p) r
  obtain ⟨-, v, hv, -⟩ := twoHandleTorusRegion_nonempty r
  obtain ⟨h, hi, -, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (convex_twoHandleCell (p := p) r) ⟨v, hopen.interior_eq.symm ▸ hv⟩ (isBounded_twoHandleCell r)
  rw [hopen.interior_eq] at hi
  exact ⟨((UnitAddTorus.isOpenQuotientMap_coe.isOpenMap.homeomorphImage
    UnitAddTorus.isOpenQuotientMap_coe.continuous.continuousOn hopen
      (injOn_coe_twoHandleCell r)).symm.trans (h.image _)).trans (Homeomorph.setCongr hi)⟩

/-! ### The regions to either side of the arcs -/

namespace HeegaardTripleRegionSystem

/-- The point `(a, b)` of the torus is the image of the vector `![a, b]`. -/
private theorem vecCons_coe (a b : ℝ) :
    (![(a : UnitAddCircle), (b : UnitAddCircle)] : UnitAddTorus (Fin 2)) =
      fun i ↦ ((![a, b] i : ℝ) : UnitAddCircle) := by
  ext i
  fin_cases i <;> rfl

/-- The point `(a, b)` of the torus lies in `R_r` when `(a + n₀, b + n₁)` lies in the piece of the
rectangle of `r`, for integers `n₀` and `n₁`; here `ρ` is the label `r` as a real number. -/
private theorem mem_twoHandleTorusRegion_of_lift {a b : ℝ} (n₀ n₁ : ℤ) {r : Fin (p + 2)} {ρ : ℝ}
    (hρ : ((r : ℕ) : ℝ) = ρ) (h₀ : -(2 * p : ℝ)⁻¹ < a + n₀) (h₁ : a + n₀ < 1 - (2 * p : ℝ)⁻¹)
    (h₂ : 0 < b + n₁) (h₃ : b + n₁ < 1) (h₄ : ρ - 1 < p * (a + n₀) + (b + n₁))
    (h₅ : p * (a + n₀) + (b + n₁) < ρ) :
    ![(a : UnitAddCircle), (b : UnitAddCircle)] ∈ twoHandleTorusRegion p r := by
  rw [vecCons_coe]
  subst hρ
  exact coe_mem_twoHandleTorusRegion ![n₀, n₁] h₀ h₁ h₂ h₃ h₄ h₅

/-- A point `t` of the `α`-arc starting at `w_m`, `m / p < t < (m + 1) / p`, has
`m < p t < m + 1` and `t ≥ 0`. -/
private theorem natCast_mul_mem_Ioo [NeZero p] {m : ℕ} {t : ℝ} (ht₀ : (m : ℝ) / p < t)
    (ht₁ : t < (m + 1) / p) : ((m : ℝ) < p * t ∧ p * t < m + 1) ∧ 0 < t := by
  have hp := natCast_pos (p := p)
  have ht : 0 < t := (div_nonneg m.cast_nonneg hp.le).trans_lt ht₀
  rw [div_lt_iff₀ hp] at ht₀
  rw [lt_div_iff₀ hp] at ht₁
  exact ⟨⟨by linarith, by linarith⟩, ht⟩

/-- A point `t > -1 / (2p)` has `p t > -1 / 2`. -/
private theorem neg_half_lt_natCast_mul [NeZero p] {t : ℝ} (ht : -(2 * p : ℝ)⁻¹ < t) :
    -(1 / 2 : ℝ) < p * t := by
  have h := mul_lt_mul_of_pos_left ht (natCast_pos (p := p))
  rw [mul_neg, natCast_mul_inv_two_mul] at h
  exact h

/-! #### The arcs of `α` -/

/-- **The region to the left of the `α`-arc from `x` to `w_0`.** For `-1 / (2p) < t < 0`, the
points `(t, ε)` for a small `ε > 0` lie in the region `alphaLeft x = 0` of `twoHandleTriple p`. -/
theorem eventually_mem_twoHandleTorusRegion_alphaLeft_inl {t : ℝ} (ht₀ : -(2 * p : ℝ)⁻¹ < t)
    (ht₁ : t < 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ![(t : UnitAddCircle), (ε : UnitAddCircle)] ∈
      twoHandleTorusRegion p ((twoHandleTriple p).alphaLeft (.inl ())) := by
  have:= neZero_of_neg_inv_two_mul_lt ht₀ ht₁
  have hpt₀ := neg_half_lt_natCast_mul ht₀
  have hpt₁ : p * t < 0 := mul_neg_of_pos_of_neg natCast_pos ht₁
  have hc := inv_two_mul_le_half (p := p)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (eventually_add_mul_lt (b := 1) hpt₁)]
    with ε (hε : 0 < ε) h₂
  rw [twoHandleTriple_alphaLeft_inl]
  refine mem_twoHandleTorusRegion_of_lift (ρ := 0) 0 0 (by simp) ?_ ?_ ?_ ?_ ?_ ?_ <;>
    push_cast <;> linarith

/-- **The region to the right of the `α`-arc from `x` to `w_0`.** For `-1 / (2p) < t < 0`, the
points `(t, ε)` for a small `ε < 0` lie in the region `alphaRight x = 1` of
`twoHandleTriple p`. -/
theorem eventually_mem_twoHandleTorusRegion_alphaRight_inl {t : ℝ} (ht₀ : -(2 * p : ℝ)⁻¹ < t)
    (ht₁ : t < 0) :
    ∀ᶠ ε : ℝ in 𝓝[<] 0, ![(t : UnitAddCircle), (ε : UnitAddCircle)] ∈
      twoHandleTorusRegion p ((twoHandleTriple p).alphaRight (.inl ())) := by
  have:= neZero_of_neg_inv_two_mul_lt ht₀ ht₁
  have hpt₀ := neg_half_lt_natCast_mul ht₀
  have hpt₁ : p * t < 0 := mul_neg_of_pos_of_neg natCast_pos ht₁
  have hc := inv_two_mul_le_half (p := p)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (eventually_lt_add_mul (b := 1) (show (-1 : ℝ) < 0 by simp)),
    mem_nhdsWithin_of_mem_nhds <|
      eventually_lt_add_mul (b := 1) (show (0 : ℝ) < p * t + 1 by linarith)]
    with ε (hε : ε < 0) h₁ h₂
  rw [twoHandleTriple_alphaRight_inl]
  refine mem_twoHandleTorusRegion_of_lift (ρ := 1) 0 1 (by simp) ?_ ?_ ?_ ?_ ?_ ?_ <;>
    push_cast <;> linarith

/-- **The region to the left of the `α`-arc starting at `w_m`.** For `t` on that arc,
`m / p < t < (m + 1) / p` and `t < 1 - 1 / (2p)`, the points `(t, ε)` for a small `ε > 0` lie in
the region `alphaLeft w_m = m + 1` of `twoHandleTriple p`. -/
theorem eventually_mem_twoHandleTorusRegion_alphaLeft_inr (m : Fin p) {t : ℝ}
    (ht₀ : (m : ℝ) / p < t) (ht₁ : t < (m + 1) / p) (ht : t < 1 - (2 * p : ℝ)⁻¹) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ![(t : UnitAddCircle), (ε : UnitAddCircle)] ∈
      twoHandleTorusRegion p ((twoHandleTriple p).alphaLeft (.inr m)) := by
  have : NeZero p := ⟨m.pos.ne'⟩
  obtain ⟨⟨hpt₀, hpt₁⟩, ht0⟩ := natCast_mul_mem_Ioo ht₀ ht₁
  have hc : (0 : ℝ) < (2 * p : ℝ)⁻¹ := inv_pos.2 (mul_pos two_pos natCast_pos)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (eventually_add_mul_lt (b := 1) hpt₁)]
    with ε (hε : 0 < ε) h₂
  rw [twoHandleTriple_alphaLeft_inr]
  refine mem_twoHandleTorusRegion_of_lift (ρ := (m : ℝ) + 1) 0 0 (by simp) ?_ ?_ ?_ ?_ ?_ ?_ <;>
    push_cast <;> linarith

/-- **The region to the right of the `α`-arc starting at `w_m`.** For `t` on that arc,
`m / p < t < (m + 1) / p` and `t < 1 - 1 / (2p)`, the points `(t, ε)` for a small `ε < 0` lie in
the region `alphaRight w_m = m + 2` of `twoHandleTriple p`. -/
theorem eventually_mem_twoHandleTorusRegion_alphaRight_inr (m : Fin p) {t : ℝ}
    (ht₀ : (m : ℝ) / p < t) (ht₁ : t < (m + 1) / p) (ht : t < 1 - (2 * p : ℝ)⁻¹) :
    ∀ᶠ ε : ℝ in 𝓝[<] 0, ![(t : UnitAddCircle), (ε : UnitAddCircle)] ∈
      twoHandleTorusRegion p ((twoHandleTriple p).alphaRight (.inr m)) := by
  have : NeZero p := ⟨m.pos.ne'⟩
  obtain ⟨⟨hpt₀, hpt₁⟩, ht0⟩ := natCast_mul_mem_Ioo ht₀ ht₁
  have hc : (0 : ℝ) < (2 * p : ℝ)⁻¹ := inv_pos.2 (mul_pos two_pos natCast_pos)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (eventually_lt_add_mul (b := 1) (show (-1 : ℝ) < 0 by simp)),
    mem_nhdsWithin_of_mem_nhds <|
      eventually_lt_add_mul (b := 1) (show (m : ℝ) + 1 < p * t + 1 by linarith)]
    with ε (hε : ε < 0) h₁ h₂
  rw [twoHandleTriple_alphaRight_inr]
  refine mem_twoHandleTorusRegion_of_lift (ρ := (m : ℝ) + 1 + 1) 0 1 (by simp) ?_ ?_ ?_ ?_ ?_ ?_ <;>
    push_cast <;> linarith

/-! #### The arcs of `γ` -/

/-- **The region to the left of the `γ`-arc from `y` to `w_0`.** For `-1 / (2p) < u < 0`, the
points `(u + p ε, -p u + ε)`, pushed off the point `(u, -p u)` of `γ` in its left normal direction
`(p, 1)` by a small `ε > 0`, lie in the region `gammaLeft y = 1` of `twoHandleTriple p`. -/
theorem eventually_mem_twoHandleTorusRegion_gammaLeft_inl {u : ℝ} (hu₀ : -(2 * p : ℝ)⁻¹ < u)
    (hu₁ : u < 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ![((u + p * ε : ℝ) : UnitAddCircle), ((-(p * u) + ε : ℝ) : UnitAddCircle)] ∈
        twoHandleTorusRegion p ((twoHandleTriple p).gammaLeft (.inl ())) := by
  have:= neZero_of_neg_inv_two_mul_lt hu₀ hu₁
  have hp := natCast_pos (p := p)
  have hpu₀ := neg_half_lt_natCast_mul hu₀
  have hpu₁ : p * u < 0 := mul_neg_of_pos_of_neg hp hu₁
  have hc := inv_two_mul_le_half (p := p)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds <|
      eventually_add_mul_lt (b := (p : ℝ)) (show u < 1 - (2 * p : ℝ)⁻¹ by linarith),
    mem_nhdsWithin_of_mem_nhds (eventually_add_mul_lt (b := 1) (show -(p * u) < 1 by linarith)),
    mem_nhdsWithin_of_mem_nhds <|
      eventually_add_mul_lt (b := (p : ℝ) ^ 2 + 1) (show (0 : ℝ) < 1 by simp)]
    with ε (hε : 0 < ε) h₁ h₂ h₃
  have hpε : 0 < p * ε := mul_pos hp hε
  have hppε : 0 < p * (p * ε) := mul_pos hp hpε
  rw [twoHandleTriple_gammaLeft_inl]
  refine mem_twoHandleTorusRegion_of_lift (ρ := 1) 0 0 (by simp) ?_ ?_ ?_ ?_ ?_ ?_ <;>
    push_cast <;> linarith

/-- **The region to the right of the `γ`-arc from `y` to `w_0`.** For `-1 / (2p) < u < 0`, the
points `(u + p ε, -p u + ε)` for a small `ε < 0`, pushed off the point `(u, -p u)` of `γ` in its
right normal direction `(-p, -1)`, lie in the region `gammaRight y = 0` of
`twoHandleTriple p`. -/
theorem eventually_mem_twoHandleTorusRegion_gammaRight_inl {u : ℝ} (hu₀ : -(2 * p : ℝ)⁻¹ < u)
    (hu₁ : u < 0) :
    ∀ᶠ ε : ℝ in 𝓝[<] 0,
      ![((u + p * ε : ℝ) : UnitAddCircle), ((-(p * u) + ε : ℝ) : UnitAddCircle)] ∈
        twoHandleTorusRegion p ((twoHandleTriple p).gammaRight (.inl ())) := by
  have:= neZero_of_neg_inv_two_mul_lt hu₀ hu₁
  have hp := natCast_pos (p := p)
  have hpu₀ := neg_half_lt_natCast_mul hu₀
  have hpu₁ : p * u < 0 := mul_neg_of_pos_of_neg hp hu₁
  have hc := inv_two_mul_le_half (p := p)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (eventually_lt_add_mul (b := (p : ℝ)) hu₀),
    mem_nhdsWithin_of_mem_nhds (eventually_lt_add_mul (b := 1) (show 0 < -(p * u) by linarith)),
    mem_nhdsWithin_of_mem_nhds <|
      eventually_lt_add_mul (b := (p : ℝ) ^ 2 + 1) (show (-1 : ℝ) < 0 by simp)]
    with ε (hε : ε < 0) h₁ h₂ h₃
  have hpε : p * ε < 0 := mul_neg_of_pos_of_neg hp hε
  have hppε : p * (p * ε) < 0 := mul_neg_of_pos_of_neg hp hpε
  rw [twoHandleTriple_gammaRight_inl]
  refine mem_twoHandleTorusRegion_of_lift (ρ := 0) 0 0 (by simp) ?_ ?_ ?_ ?_ ?_ ?_ <;>
    push_cast <;> linarith

/-- **The region to the left of the `γ`-arc starting at `w_m`.** For `u` on that arc,
`m / p < u < (m + 1) / p` and `u < 1 - 1 / (2p)`, the points `(u + p ε, -p u + ε)`, pushed off the
point `(u, -p u)` of `γ` in its left normal direction `(p, 1)` by a small `ε > 0`, lie in the
region `gammaLeft w_m = m + 2` of `twoHandleTriple p`. -/
theorem eventually_mem_twoHandleTorusRegion_gammaLeft_inr (m : Fin p) {u : ℝ}
    (hu₀ : (m : ℝ) / p < u) (hu₁ : u < (m + 1) / p) (hu : u < 1 - (2 * p : ℝ)⁻¹) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ![((u + p * ε : ℝ) : UnitAddCircle), ((-(p * u) + ε : ℝ) : UnitAddCircle)] ∈
        twoHandleTorusRegion p ((twoHandleTriple p).gammaLeft (.inr m)) := by
  have : NeZero p := ⟨m.pos.ne'⟩
  have hp := natCast_pos (p := p)
  obtain ⟨⟨hpu₀, hpu₁⟩, hu0⟩ := natCast_mul_mem_Ioo hu₀ hu₁
  have hc : (0 : ℝ) < (2 * p : ℝ)⁻¹ := inv_pos.2 (mul_pos two_pos hp)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (eventually_add_mul_lt (b := (p : ℝ)) hu),
    mem_nhdsWithin_of_mem_nhds <|
      eventually_add_mul_lt (b := 1) (show (m : ℝ) + 1 - p * u < 1 by linarith),
    mem_nhdsWithin_of_mem_nhds <|
      eventually_add_mul_lt (b := (p : ℝ) ^ 2 + 1) (show (m : ℝ) + 1 < m + 2 by linarith)]
    with ε (hε : 0 < ε) h₁ h₂ h₃
  have hpε : 0 < p * ε := mul_pos hp hε
  have hppε : 0 < p * (p * ε) := mul_pos hp hpε
  rw [twoHandleTriple_gammaLeft_inr]
  refine mem_twoHandleTorusRegion_of_lift (ρ := (m : ℝ) + 1 + 1) 0 (m + 1) (by simp)
    ?_ ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> linarith

/-- **The region to the right of the `γ`-arc starting at `w_m`.** For `u` on that arc,
`m / p < u < (m + 1) / p` and `u < 1 - 1 / (2p)`, the points `(u + p ε, -p u + ε)` for a small
`ε < 0`, pushed off the point `(u, -p u)` of `γ` in its right normal direction `(-p, -1)`, lie in
the region `gammaRight w_m = m + 1` of `twoHandleTriple p`. -/
theorem eventually_mem_twoHandleTorusRegion_gammaRight_inr (m : Fin p) {u : ℝ}
    (hu₀ : (m : ℝ) / p < u) (hu₁ : u < (m + 1) / p) (hu : u < 1 - (2 * p : ℝ)⁻¹) :
    ∀ᶠ ε : ℝ in 𝓝[<] 0,
      ![((u + p * ε : ℝ) : UnitAddCircle), ((-(p * u) + ε : ℝ) : UnitAddCircle)] ∈
        twoHandleTorusRegion p ((twoHandleTriple p).gammaRight (.inr m)) := by
  have : NeZero p := ⟨m.pos.ne'⟩
  have hp := natCast_pos (p := p)
  obtain ⟨⟨hpu₀, hpu₁⟩, hu0⟩ := natCast_mul_mem_Ioo hu₀ hu₁
  have hc : (0 : ℝ) < (2 * p : ℝ)⁻¹ := inv_pos.2 (mul_pos two_pos hp)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds <|
      eventually_lt_add_mul (b := (p : ℝ)) (show -(2 * p : ℝ)⁻¹ < u by linarith),
    mem_nhdsWithin_of_mem_nhds <|
      eventually_lt_add_mul (b := 1) (show (0 : ℝ) < m + 1 - p * u by linarith),
    mem_nhdsWithin_of_mem_nhds <|
      eventually_lt_add_mul (b := (p : ℝ) ^ 2 + 1) (show (m : ℝ) < m + 1 by linarith)]
    with ε (hε : ε < 0) h₁ h₂ h₃
  have hpε : p * ε < 0 := mul_neg_of_pos_of_neg hp hε
  have hppε : p * (p * ε) < 0 := mul_neg_of_pos_of_neg hp hpε
  rw [twoHandleTriple_gammaRight_inr]
  refine mem_twoHandleTorusRegion_of_lift (ρ := (m : ℝ) + 1) 0 (m + 1) (by simp)
    ?_ ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> linarith

/-! #### The arcs of `β` -/

/-- **The region to the left of the `β`-arc from `x` to `y`.** That arc of `β`, oriented by
decreasing `y`, covers `-1 / 2 < y < 0`. For such `y`, the points `(-1 / (2p) + ε, y)`, pushed off
`β` in its left normal direction `(1, 0)` by a small `ε > 0`, lie in the region `betaLeft x = 1`
of `twoHandleTriple p`. -/
theorem eventually_mem_twoHandleTorusRegion_betaLeft_inl {y : ℝ} (hy₀ : -(1 / 2 : ℝ) < y)
    (hy₁ : y < 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ![((-(2 * p : ℝ)⁻¹ + ε : ℝ) : UnitAddCircle), (y : UnitAddCircle)] ∈
        twoHandleTorusRegion p ((twoHandleTriple p).betaLeft (.inl ())) := by
  have hpc := natCast_mul_inv_two_mul_le p
  have hpc₀ : 0 ≤ (p : ℝ) * (2 * p : ℝ)⁻¹ := by positivity
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds <|
      eventually_add_mul_lt (b := 1) (show -(2 * p : ℝ)⁻¹ < 1 - (2 * p : ℝ)⁻¹ by linarith),
    mem_nhdsWithin_of_mem_nhds <|
      eventually_add_mul_lt (b := (p : ℝ)) (show y - p * (2 * p : ℝ)⁻¹ < 0 by linarith)]
    with ε (hε : 0 < ε) h₁ h₂
  have hpε : 0 ≤ p * ε := mul_nonneg p.cast_nonneg hε.le
  rw [twoHandleTriple_betaLeft_inl]
  refine mem_twoHandleTorusRegion_of_lift (ρ := 1) 0 1 (by simp) ?_ ?_ ?_ ?_ ?_ ?_ <;>
    push_cast <;> linarith

/-- **The region to the right of the `β`-arc from `x` to `y`.** For `-1 / 2 < y < 0`, the points
`(-1 / (2p) + ε, y)` for a small `ε < 0`, pushed off `β` in its right normal direction `(-1, 0)`,
lie in the region `betaRight x = p + 1` of `twoHandleTriple p`. -/
theorem eventually_mem_twoHandleTorusRegion_betaRight_inl {y : ℝ} (hy₀ : -(1 / 2 : ℝ) < y)
    (hy₁ : y < 0) :
    ∀ᶠ ε : ℝ in 𝓝[<] 0,
      ![((-(2 * p : ℝ)⁻¹ + ε : ℝ) : UnitAddCircle), (y : UnitAddCircle)] ∈
        twoHandleTorusRegion p ((twoHandleTriple p).betaRight (.inl ())) := by
  have hpc := natCast_mul_inv_two_mul_le p
  have hpc₀ : 0 ≤ (p : ℝ) * (2 * p : ℝ)⁻¹ := by positivity
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds <|
      eventually_lt_add_mul (b := 1) (show -(2 * p : ℝ)⁻¹ < 1 - (2 * p : ℝ)⁻¹ by linarith),
    mem_nhdsWithin_of_mem_nhds <|
      eventually_lt_add_mul (b := (p : ℝ)) (show 0 < 1 + y - p * (2 * p : ℝ)⁻¹ by linarith)]
    with ε (hε : ε < 0) h₁ h₂
  have hpε : p * ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos p.cast_nonneg hε.le
  rw [twoHandleTriple_betaRight_inl]
  refine mem_twoHandleTorusRegion_of_lift (ρ := (p : ℝ) + 1) 1 1 (by simp) ?_ ?_ ?_ ?_ ?_ ?_ <;>
    push_cast <;> linarith

/-- **The region to the left of the `β`-arc from `y` to `x`.** That arc of `β`, oriented by
decreasing `y`, covers `0 < y < 1 / 2`. For such `y`, the points `(-1 / (2p) + ε, y)`, pushed off
`β` in its left normal direction `(1, 0)` by a small `ε > 0`, lie in the region `betaLeft y = 0` of
`twoHandleTriple p`. -/
theorem eventually_mem_twoHandleTorusRegion_betaLeft_inr [NeZero p] {y : ℝ} (hy₀ : 0 < y)
    (hy₁ : y < 1 / 2) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ![((-(2 * p : ℝ)⁻¹ + ε : ℝ) : UnitAddCircle), (y : UnitAddCircle)] ∈
        twoHandleTorusRegion p ((twoHandleTriple p).betaLeft (.inr ())) := by
  have hp := natCast_pos (p := p)
  have hpc := natCast_mul_inv_two_mul (p := p)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds <|
      eventually_add_mul_lt (b := 1) (show -(2 * p : ℝ)⁻¹ < 1 - (2 * p : ℝ)⁻¹ by linarith),
    mem_nhdsWithin_of_mem_nhds <|
      eventually_add_mul_lt (b := (p : ℝ)) (show y - 1 / 2 < 0 by linarith)]
    with ε (hε : 0 < ε) h₁ h₂
  have hpε : 0 < p * ε := mul_pos hp hε
  rw [twoHandleTriple_betaLeft_inr]
  refine mem_twoHandleTorusRegion_of_lift (ρ := 0) 0 0 (by simp) ?_ ?_ ?_ ?_ ?_ ?_ <;>
    push_cast <;> linarith

/-- **The region to the right of the `β`-arc from `y` to `x`.** For `0 < y < 1 / 2`, the points
`(-1 / (2p) + ε, y)` for a small `ε < 0`, pushed off `β` in its right normal direction `(-1, 0)`,
lie in the region `betaRight y = p` of `twoHandleTriple p`. -/
theorem eventually_mem_twoHandleTorusRegion_betaRight_inr [NeZero p] {y : ℝ} (hy₀ : 0 < y)
    (hy₁ : y < 1 / 2) :
    ∀ᶠ ε : ℝ in 𝓝[<] 0,
      ![((-(2 * p : ℝ)⁻¹ + ε : ℝ) : UnitAddCircle), (y : UnitAddCircle)] ∈
        twoHandleTorusRegion p ((twoHandleTriple p).betaRight (.inr ())) := by
  have hp := natCast_pos (p := p)
  have hpc := natCast_mul_inv_two_mul (p := p)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds <|
      eventually_lt_add_mul (b := 1) (show -(2 * p : ℝ)⁻¹ < 1 - (2 * p : ℝ)⁻¹ by linarith),
    mem_nhdsWithin_of_mem_nhds <|
      eventually_lt_add_mul (b := (p : ℝ)) (show (p : ℝ) - 1 < p - 1 / 2 + y by linarith)]
    with ε (hε : ε < 0) h₁ h₂
  have hpε : p * ε < 0 := mul_neg_of_pos_of_neg hp hε
  rw [twoHandleTriple_betaRight_inr]
  refine mem_twoHandleTorusRegion_of_lift (ρ := (p : ℝ)) 1 0 (by simp) ?_ ?_ ?_ ?_ ?_ ?_ <;>
    push_cast <;> linarith

end HeegaardTripleRegionSystem

end TauCeti
