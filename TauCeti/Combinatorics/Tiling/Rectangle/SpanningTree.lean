/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.UnitCurrent
public import TauCeti.Combinatorics.Tiling.Rectangle.SmithNetwork
import TauCeti.Combinatorics.Tiling.Rectangle.Connected
import TauCeti.Combinatorics.Tiling.Rectangle.Grid.SmithNetwork
import TauCeti.Combinatorics.Tiling.Rectangle.Kirchhoff
import TauCeti.Combinatorics.Tiling.Rectangle.Resistance

/-!
# The sides of a tiled rectangle through spanning trees

Kirchhoff's theorems express the voltages and the currents of an electrical network through its
spanning trees, a tree `T` having the weight `∏_{e ∈ T} c e`. In the Smith network of a tiling of a
rectangle of width `W` and height `H`, the voltages are the levels of the segments and the currents
are the widths of the tiles, both divided by `W`. So the spanning trees of the Smith network
determine the sides of the tiles. Write `C` for the total weight of the spanning trees.

* `TauCeti.RectTiling.level_mul_sum_prod_edgeCond`: `C` times the level of a segment `p` is `W`
  times the weight of the forests with two trees, rooted at the top and the bottom edge, in which
  `p` is joined to the top edge.
* `TauCeti.RectTiling.exists_nat_mul_eq_of_squares` is the **integrality theorem** of Brooks,
  Smith, Stone and Tutte. In a tiling by squares `C` is a positive integer, and once the rectangle
  is scaled to have width `C`, its height and the sides of all squares are integers.
  `TauCeti.RectTiling.exists_nat_mul_eq_of_forall_exists_nat` is the same statement for tiles whose
  ratios of width to height are integers.
* `TauCeti.RectTiling.sub_div_W_eq_integral_pathCrossing` is **Kirchhoff's count** for tiles. The
  total width of the tiles from a segment `p` down to a segment `q`, minus that of the tiles from
  `q` down to `p`, is `W` times the expected signed number of crossings of `(p, q)` by the path from
  the top to the bottom edge in the weighted uniform spanning tree.
* `TauCeti.RectTiling.a_div_W_eq_integral_pathCrossing` and
  `TauCeti.RectTiling.a_mul_numSpanningTrees_eq_sum_pathCrossing_mul_W` give Kirchhoff's count for a
  single square of a perfect squared rectangle, a tiling by squares of pairwise distinct sides.
  All spanning trees then have weight `1`, and the side of a square, scaled so that the rectangle
  has width `C`, is the number of spanning trees whose path from the top to the bottom edge crosses
  the square downwards, minus the number of those whose path crosses it upwards.

For a tiling by squares the conductance between two segments is the number of squares between them.
So `C` is the number of spanning trees of the multigraph with one edge for each square: a spanning
tree of the network of weight `w` lies below `w` spanning trees of the multigraph.

## References

* R. L. Brooks, C. A. B. Smith, A. H. Stone and W. T. Tutte, *The dissection of rectangles
  into squares*, Duke Math. J. 7 (1940), 312–340, (2.13) and (2.14), p. 316, and §3.1 and (3.13),
  p. 318.
-/

public section

noncomputable section

open Finset MeasureTheory SimpleGraph

namespace TauCeti

namespace RectTiling

variable {ι : Type*} (D : RectTiling ι) [Fintype ι]

/-! ### Levels through spanning forests -/

/-- **Levels through two-component forests.** The level of a segment `p`, times the total weight of
the spanning trees of the Smith network, is the width `W` of the rectangle times the total weight of
the spanning forests rooted at the top and the bottom edge in which `p` is joined to the top edge.
The weight of a forest is the product of the conductances of its edges. -/
theorem level_mul_sum_prod_edgeCond [DecidableRel D.smithNetwork.graph.Adj] {i₀ j₀ : ι}
    (hi₀ : D.y i₀ + D.b i₀ = D.H) (hj₀ : D.y j₀ = 0) (p : D.SmithVertex) :
    D.level p * ∑ T ∈ D.smithNetwork.graph.spanningTrees, ∏ e ∈ T, D.smithNetwork.edgeCond e =
      D.W * ∑ F ∈ D.smithNetwork.graph.rootedForests {D.topOf i₀, D.bottomOf j₀} with
        (fromEdgeSet ((F : Finset (Sym2 D.SmithVertex)) : Set (Sym2 D.SmithVertex))).Reachable
          p (D.topOf i₀), ∏ e ∈ F, D.smithNetwork.edgeCond e := by
  have hne : D.topOf i₀ ≠ D.bottomOf j₀ := by
    refine ne_of_apply_ne D.level ?_
    rw [level_topOf, level_bottomOf, hi₀, hj₀]
    exact D.H_pos.ne'
  have hC := D.smithNetwork.sum_prod_edgeCond_pos_iff.2 D.smithNetwork_connected
  rw [D.level_eq_mul_voltage hi₀ hj₀, D.smithNetwork.voltage_eq_sum_rootedForests_div hne,
    mul_assoc, div_mul_cancel₀ _ hC.ne']

/-! ### Integrality -/

/-- **Integrality for tiles of integer aspect ratio.** Suppose that the width of every tile is an
integer multiple of its height. Then the total weight `C` of the spanning trees of the Smith network
is a positive integer, and once the rectangle is scaled to have width `C`, its height and the sides
of all tiles are integers: `H C = n W`, `a i C = k W` and `b i C = m W` for natural numbers `n`,
`k` and `m`. -/
theorem exists_nat_mul_eq_of_forall_exists_nat [DecidableRel D.smithNetwork.graph.Adj]
    (h : ∀ i, ∃ k : ℕ, D.a i / D.b i = k) :
    ∃ C : ℕ, 0 < C ∧
      ∑ T ∈ D.smithNetwork.graph.spanningTrees, ∏ e ∈ T, D.smithNetwork.edgeCond e = C ∧
      (∃ n : ℕ, D.H * C = n * D.W) ∧
      ∀ i, (∃ k : ℕ, D.a i * C = k * D.W) ∧ ∃ m : ℕ, D.b i * C = m * D.W := by
  -- All weights of forests are natural numbers.
  have hw (s : Finset (Finset (Sym2 D.SmithVertex))) :
      ∑ F ∈ s, ∏ e ∈ F, D.smithNetwork.edgeCond e ∈ (Nat.castRingHom ℝ).rangeS :=
    sum_mem fun F _ => prod_mem fun e _ =>
      D.edgeCond_smithNetwork_mem (fun i => (h i).imp fun _ hk => hk.symm) e
  obtain ⟨C, hC⟩ := hw D.smithNetwork.graph.spanningTrees
  rw [Nat.coe_castRingHom] at hC
  have hC0 : (0 : ℝ) < C :=
    hC ▸ D.smithNetwork.sum_prod_edgeCond_pos_iff.2 D.smithNetwork_connected
  obtain ⟨i₀, hi₀⟩ := D.exists_y_add_b_eq_H
  obtain ⟨j₀, hj₀⟩ := D.exists_y_eq_zero
  have hlevel (p : D.SmithVertex) : ∃ n : ℕ, D.level p * C = n * D.W := by
    obtain ⟨n, hn⟩ := hw {F ∈ D.smithNetwork.graph.rootedForests {D.topOf i₀, D.bottomOf j₀} |
      (fromEdgeSet ((F : Finset (Sym2 D.SmithVertex)) : Set (Sym2 D.SmithVertex))).Reachable
        p (D.topOf i₀)}
    refine ⟨n, ?_⟩
    rw [hC, D.level_mul_sum_prod_edgeCond hi₀ hj₀, ← hn, Nat.coe_castRingHom, mul_comm]
  -- The height of a tile is the difference of two levels.
  have hb (i : ι) : ∃ m : ℕ, D.b i * C = m * D.W := by
    obtain ⟨n, hn⟩ := hlevel (D.topOf i)
    obtain ⟨m, hm⟩ := hlevel (D.bottomOf i)
    rw [level_topOf] at hn
    rw [level_bottomOf] at hm
    have hbi : D.b i * C = (n - m) * D.W := by linear_combination hn - hm
    have hmn : (m : ℝ) ≤ n :=
      sub_nonneg.1 (pos_of_mul_pos_left (hbi ▸ mul_pos (D.b_pos i) hC0) D.W_pos.le).le
    exact ⟨n - m, by rw [Nat.cast_sub (mod_cast hmn), hbi]⟩
  refine ⟨C, mod_cast hC0, hC.symm, ?_, fun i => ⟨?_, hb i⟩⟩
  · simpa [hi₀] using hlevel (D.topOf i₀)
  · obtain ⟨k, hk⟩ := h i
    obtain ⟨m, hm⟩ := hb i
    refine ⟨k * m, ?_⟩
    rw [(div_eq_iff (D.b_pos i).ne').1 hk, mul_assoc, hm, Nat.cast_mul, mul_assoc]

/-- **Integrality** (Brooks, Smith, Stone and Tutte). For a tiling by squares, let `C` be the total
weight of the spanning trees of the Smith network, the number of spanning trees of the multigraph
with one edge for each square. Then `C` is a positive integer, and once the rectangle is scaled to
have width `C`, its height and the sides of all squares are integers: `H C = n W` and `a i C = m W`
for natural numbers `n` and `m`. -/
theorem exists_nat_mul_eq_of_squares [DecidableRel D.smithNetwork.graph.Adj]
    (hsq : ∀ i, D.a i = D.b i) :
    ∃ C : ℕ, 0 < C ∧
      ∑ T ∈ D.smithNetwork.graph.spanningTrees, ∏ e ∈ T, D.smithNetwork.edgeCond e = C ∧
      (∃ n : ℕ, D.H * C = n * D.W) ∧ ∀ i, ∃ m : ℕ, D.a i * C = m * D.W := by
  obtain ⟨C, hC0, hC, hH, hab⟩ := D.exists_nat_mul_eq_of_forall_exists_nat
    fun i => ⟨1, by rw [hsq, div_self (D.b_pos i).ne', Nat.cast_one]⟩
  exact ⟨C, hC0, hC, hH, fun i => (hab i).1⟩

/-- The hypothesis of `exists_nat_mul_eq_of_squares` is needed: the rectangle `[0, 1) × [0, 2)`,
tiled by itself, has a Smith network of two segments joined by conductance `1 / 2`, whose spanning
trees have total weight `1 / 2`. -/
example [DecidableRel (grid 1 1 one_pos two_pos).smithNetwork.graph.Adj] :
    ∑ T ∈ (grid 1 1 one_pos two_pos).smithNetwork.graph.spanningTrees,
      ∏ e ∈ T, (grid 1 1 one_pos two_pos).smithNetwork.edgeCond e = 1 / 2 := by
  rw [sum_prod_edgeCond_grid, Nat.cast_one, one_mul, pow_one]

/-! ### Kirchhoff's count -/

/-- **Widths are currents.** The unit current from the top edge to the bottom edge carries across
`(p, q)` the total width of the tiles from `p` down to `q`, minus that of the tiles from `q` down to
`p`, divided by the width of the rectangle. -/
theorem transferCurrent_smithNetwork {i₀ j₀ : ι} (hi₀ : D.y i₀ + D.b i₀ = D.H) (hj₀ : D.y j₀ = 0)
    (p q : D.SmithVertex) :
    D.smithNetwork.transferCurrent (D.topOf i₀, D.bottomOf j₀) (p, q) =
      (∑ i with D.topOf i = p ∧ D.bottomOf i = q, D.a i -
        ∑ i with D.topOf i = q ∧ D.bottomOf i = p, D.a i) / D.W := by
  rw [eq_div_iff D.W_pos.ne', ElectricalNetwork.transferCurrent_apply, smithNetwork_cond,
    smithCond_def, ← downwardCond_mul_level_sub, ← downwardCond_mul_level_sub,
    D.level_eq_mul_voltage hi₀ hj₀ p, D.level_eq_mul_voltage hi₀ hj₀ q]
  ring

/-- **Kirchhoff's count for tiles.** The total width of the tiles from `p` down to `q`, minus that
of the tiles from `q` down to `p`, divided by the width of the rectangle, is the expected signed
crossing of `(p, q)` by the path from the top edge to the bottom edge in the weighted uniform
spanning tree of the Smith network. -/
theorem sub_div_W_eq_integral_pathCrossing {i₀ j₀ : ι} (hi₀ : D.y i₀ + D.b i₀ = D.H)
    (hj₀ : D.y j₀ = 0) (p q : D.SmithVertex) :
    (∑ i with D.topOf i = p ∧ D.bottomOf i = q, D.a i -
        ∑ i with D.topOf i = q ∧ D.bottomOf i = p, D.a i) / D.W =
      ∫ T, (pathCrossing T (D.topOf i₀) (D.bottomOf j₀) p q : ℝ) ∂D.smithNetwork.ust := by
  rw [← D.transferCurrent_smithNetwork hi₀ hj₀,
    ElectricalNetwork.transferCurrent_eq_integral_pathCrossing]

/-- **Kirchhoff's count for one tile.** The width of a tile, divided by the width of the rectangle,
is the expected signed crossing from the segment above the tile to the segment below it, by the path
from the top edge to the bottom edge in the weighted uniform spanning tree, times the share of the
tile in the conductance between these two segments. The share is `1` when no other tile joins the
two segments. -/
theorem a_div_W_eq_aspectRatio_div_cond_mul_integral_pathCrossing {i₀ j₀ : ι}
    (hi₀ : D.y i₀ + D.b i₀ = D.H) (hj₀ : D.y j₀ = 0) (i : ι) :
    D.a i / D.W = D.aspectRatio i / D.smithNetwork.cond (D.topOf i) (D.bottomOf i) *
      ∫ T, (pathCrossing T (D.topOf i₀) (D.bottomOf j₀) (D.topOf i) (D.bottomOf i) : ℝ)
        ∂D.smithNetwork.ust := by
  have hc : D.smithNetwork.cond (D.topOf i) (D.bottomOf i) ≠ 0 :=
    (D.smithNetwork.cond_pos_of_adj (D.smithNetwork_adj_topOf_bottomOf i)).ne'
  -- The height of the tile is the drop of the level, so of `W` times the voltage, across it.
  have hb : D.b i = D.level (D.topOf i) - D.level (D.bottomOf i) := by simp
  rw [D.level_eq_mul_voltage hi₀ hj₀, D.level_eq_mul_voltage hi₀ hj₀ (D.bottomOf i)] at hb
  have ha : D.aspectRatio i * D.b i = D.a i := by
    rw [aspectRatio_apply, div_mul_cancel₀ _ (D.b_pos i).ne']
  rw [← ElectricalNetwork.transferCurrent_eq_integral_pathCrossing,
    ElectricalNetwork.transferCurrent_apply, ← mul_assoc, div_mul_cancel₀ _ hc,
    div_eq_iff D.W_pos.ne']
  linear_combination D.aspectRatio i * hb - ha

/-- **Kirchhoff's count for a perfect squared rectangle.** In a tiling by squares of pairwise
distinct sides, the side of a square divided by the width of the rectangle is the expected signed
crossing from the segment above the square to the segment below it, by the path from the top edge to
the bottom edge in the uniform spanning tree of the Smith network. -/
theorem a_div_W_eq_integral_pathCrossing (hD : ∀ i, D.a i = D.b i)
    (hinj : Function.Injective D.a) {i₀ j₀ : ι} (hi₀ : D.y i₀ + D.b i₀ = D.H) (hj₀ : D.y j₀ = 0)
    (i : ι) :
    D.a i / D.W =
      ∫ T, (pathCrossing T (D.topOf i₀) (D.bottomOf j₀) (D.topOf i) (D.bottomOf i) : ℝ)
        ∂D.smithNetwork.ust := by
  rw [D.a_div_W_eq_aspectRatio_div_cond_mul_integral_pathCrossing hi₀ hj₀,
    D.smithNetwork_cond_eq_one_of_adj hD hinj (D.smithNetwork_adj_topOf_bottomOf i),
    aspectRatio_apply, hD, div_self (D.b_pos i).ne', div_one, one_mul]

/-- **The sides of a perfect squared rectangle count spanning trees.** Let a rectangle be tiled by
squares of pairwise distinct sides, and scale it so that its width is the number of spanning trees
of the Smith network. Then the side of a square is the sum over the spanning trees of the signed
crossing from the segment above the square to the segment below it, by the path from the top edge to
the bottom edge. -/
theorem a_mul_numSpanningTrees_eq_sum_pathCrossing_mul_W [DecidableRel D.smithNetwork.graph.Adj]
    (hD : ∀ i, D.a i = D.b i) (hinj : Function.Injective D.a) {i₀ j₀ : ι}
    (hi₀ : D.y i₀ + D.b i₀ = D.H) (hj₀ : D.y j₀ = 0) (i : ι) :
    D.a i * D.smithNetwork.graph.numSpanningTrees =
      (∑ T ∈ D.smithNetwork.graph.spanningTrees,
        pathCrossing T (D.topOf i₀) (D.bottomOf j₀) (D.topOf i) (D.bottomOf i) : ℤ) * D.W := by
  have hc ⦃p q : D.SmithVertex⦄ (h : D.smithNetwork.graph.Adj p q) :=
    D.smithNetwork_cond_eq_one_of_adj hD hinj h
  have hC : (0 : ℝ) < D.smithNetwork.graph.numSpanningTrees :=
    Nat.cast_pos.2 (numSpanningTrees_pos_iff.2 D.smithNetwork_connected)
  rw [← div_eq_div_iff D.W_pos.ne' hC.ne', D.a_div_W_eq_integral_pathCrossing hD hinj hi₀ hj₀,
    ElectricalNetwork.integral_ust,
    D.smithNetwork.sum_prod_edgeCond_eq_numSpanningTrees_of_cond_eq_one hc, Int.cast_sum, sum_div]
  refine sum_congr rfl fun T hT => ?_
  rw [D.smithNetwork.prod_edgeCond_eq_one_of_cond_eq_one hc
    (Set.subset_toFinset.1 (mem_spanningTrees.1 hT).1), smul_eq_mul, one_div_mul_eq_div]

end RectTiling

end TauCeti
