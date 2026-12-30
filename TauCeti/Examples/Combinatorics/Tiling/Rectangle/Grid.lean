/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Rectangle.Grid.SmithNetwork
import TauCeti.Combinatorics.ElectricalNetwork.UnitCurrent

/-!
# Small grids as electrical networks

The Smith networks of the smallest grid tilings, with the values of their conductances,
resistances and voltages.

* A single tile `[0, 1) × [0, 2)` is a resistor of resistance `2`. The total weight of the spanning
  trees is `1 / 2`, so this weight need not be an integer when the tiles are not squares.
* Two unit squares side by side are two unit resistors in parallel, of resistance `1 / 2`. One above
  the other they are in series, of resistance `2`.
* The `2 × 2` grid of unit squares has three segments, at levels `0`, `1` and `2`, with conductance
  `2` between consecutive ones. Its resistance is `1`, and the voltages are `0`, `1 / 2` and `1`.
  The level is harmonic at the middle segment but not at the poles, where the sums are `2` and `-2`.
  The only spanning tree of the network has weight `4`, the number of spanning trees of the Smith
  multigraph, and its path from the top to the bottom edge crosses from the top to the middle
  segment.
* In the `2 × 2` grid, the top sides of the two lower squares meet only at the point `(1, 1)`. If
  sides had to overlap in an interval of positive length to meet, then no side in the left column
  would be linked to a side in the right column, and the top edge would not be a single vertex.
-/

public section

open MeasureTheory SimpleGraph

namespace TauCeti.Examples.RectTilingGrid

open RectTiling

/-! ### A single tile -/

/-- The tile `[0, 1) × [0, 2)` as a tiling of itself. -/
noncomputable abbrev tallTile : RectTiling (Fin 1 × Fin 1) := grid 1 1 one_pos two_pos

/-- Segment `s` of the single tile: the bottom side for `s = 0` and the top side for `s = 1`. -/
noncomputable abbrev tallTileSegment : Fin 2 ≃ tallTile.SmithVertex :=
  gridSegment 1 1 one_pos two_pos

example : Fintype.card tallTile.SmithVertex = 2 := card_smithVertex_grid ..

/-- A tile twice as high as wide has conductance `1 / 2`. -/
example : tallTile.smithNetwork.cond (tallTileSegment 1) (tallTileSegment 0) = 1 / 2 := by
  simp [pathGraph_adj]

example : tallTile.smithNetwork.effResistance (tallTileSegment 1) (tallTileSegment 0) = 2 :=
  (effResistance_grid 1 1 one_pos two_pos).trans (by norm_num)

/-- The total weight of the spanning trees is not an integer. -/
example [DecidableRel tallTile.smithNetwork.graph.Adj] :
    ∑ T ∈ tallTile.smithNetwork.graph.spanningTrees,
      forestWeight tallTile.smithNetwork.edgeCond T = 1 / 2 :=
  (sum_forestWeight_edgeCond_grid 1 1 one_pos two_pos).trans (by norm_num)

/-! ### Two unit squares in parallel and in series -/

/-- Two unit squares side by side: two unit resistors in parallel. -/
example : (grid 2 1 one_pos one_pos).smithNetwork.effResistance
    (gridSegment 2 1 one_pos one_pos 1) (gridSegment 2 1 one_pos one_pos 0) = 1 / 2 :=
  (effResistance_grid 2 1 one_pos one_pos).trans (by norm_num)

/-- Two unit squares one above the other: two unit resistors in series. -/
example : (grid 1 2 one_pos one_pos).smithNetwork.effResistance
    (gridSegment 1 2 one_pos one_pos 2) (gridSegment 1 2 one_pos one_pos 0) = 2 :=
  (effResistance_grid 1 2 one_pos one_pos).trans (by norm_num)

/-! ### The `2 × 2` grid -/

/-- The tiling of the `2 × 2` square by four unit squares. -/
noncomputable abbrev squareGrid : RectTiling (Fin 2 × Fin 2) := grid 2 2 one_pos one_pos

/-- The segments of the `2 × 2` grid: the bottom edge, the middle line and the top edge. -/
noncomputable abbrev squareGridSegment : Fin 3 ≃ squareGrid.SmithVertex :=
  gridSegment 2 2 one_pos one_pos

example : Fintype.card squareGrid.SmithVertex = 3 := card_smithVertex_grid ..

/-- Segment `s` lies at level `s`. -/
example (s : Fin 3) : squareGrid.level (squareGridSegment s) = s := by simp

/-- The bottom edge and the middle line are joined by two unit resistors. -/
example : squareGrid.smithNetwork.cond (squareGridSegment 0) (squareGridSegment 1) = 2 := by
  simp [pathGraph_adj]

/-- The middle line and the top edge are joined by two unit resistors. -/
theorem cond_top_middle :
    squareGrid.smithNetwork.cond (squareGridSegment 2) (squareGridSegment 1) = 2 := by
  simp [pathGraph_adj]

/-- No square joins the bottom edge to the top edge. -/
example : squareGrid.smithNetwork.cond (squareGridSegment 0) (squareGridSegment 2) = 0 := by
  simp [pathGraph_adj]

/-- A sum over the segments of the `2 × 2` grid, from the bottom to the top. -/
theorem sum_squareGrid (f : squareGrid.SmithVertex → ℝ) :
    ∑ q, f q = f (squareGridSegment 0) + f (squareGridSegment 1) + f (squareGridSegment 2) := by
  rw [← squareGridSegment.sum_comp, Fin.sum_univ_three]

/-- The level is harmonic at the middle line, as `2 (0 - 1) + 2 (2 - 1) = 0`. -/
example : squareGrid.smithNetwork.HarmonicAt squareGrid.level (squareGridSegment 1) := by
  rw [ElectricalNetwork.harmonicAt_def, sum_squareGrid]
  norm_num [pathGraph_adj]

/-- The level is not harmonic at the top edge, where the sum is minus the width. -/
example : ∑ q, squareGrid.smithNetwork.cond (squareGridSegment 2) q *
    (squareGrid.level q - squareGrid.level (squareGridSegment 2)) = -2 := by
  rw [sum_squareGrid]
  norm_num [pathGraph_adj]

/-- The level is not harmonic at the bottom edge, where the sum is the width. -/
example : ∑ q, squareGrid.smithNetwork.cond (squareGridSegment 0) q *
    (squareGrid.level q - squareGrid.level (squareGridSegment 0)) = 2 := by
  rw [sum_squareGrid]
  norm_num [pathGraph_adj]

example : squareGrid.smithNetwork.effResistance (squareGridSegment 2) (squareGridSegment 0) = 1 :=
  (effResistance_grid 2 2 one_pos one_pos).trans (by norm_num)

/-- The voltage of the unit current from the top to the bottom edge is `s / 2` on segment `s`. -/
theorem voltage_squareGrid (s : Fin 3) :
    squareGrid.smithNetwork.voltage (squareGridSegment 2) (squareGridSegment 0)
      (squareGridSegment s) = s / 2 :=
  (voltage_grid 2 2 one_pos one_pos s).trans (by norm_num)

/-- The spanning trees have total weight `4`: one of two squares is chosen in each row. -/
example [DecidableRel squareGrid.smithNetwork.graph.Adj] :
    ∑ T ∈ squareGrid.smithNetwork.graph.spanningTrees,
      forestWeight squareGrid.smithNetwork.edgeCond T = 4 :=
  (sum_forestWeight_edgeCond_grid 2 2 one_pos one_pos).trans (by norm_num)

/-- The Smith multigraph, with one edge for each square, has four spanning trees. -/
example : Nat.card squareGrid.smithMultigraph.SpanningTree = 4 :=
  card_spanningTree_smithMultigraph_grid 2 2 one_pos one_pos

/-- The network is a path, so it has only one spanning tree. -/
example [DecidableRel squareGrid.smithNetwork.graph.Adj] :
    squareGrid.smithNetwork.graph.numSpanningTrees = 1 :=
  (isTree_smithNetwork_grid 2 2 one_pos one_pos).numSpanningTrees_eq_one

/-- Kirchhoff's count: the expected signed number of crossings from the top edge to the middle line
is `1`, the width `2` of the two squares between them divided by the width `2` of the
rectangle. -/
example : ∫ T, (pathCrossing T (squareGridSegment 2) (squareGridSegment 0) (squareGridSegment 2)
    (squareGridSegment 1) : ℝ) ∂squareGrid.smithNetwork.ust = 1 := by
  rw [← ElectricalNetwork.transferCurrent_eq_integral_pathCrossing,
    ElectricalNetwork.transferCurrent_apply, cond_top_middle, voltage_squareGrid,
    voltage_squareGrid]
  norm_num

/-! ### Contact at a single point -/

/-- The top sides of the two lower squares meet. -/
example : squareGrid.SidesMeet (true, 0, 0) (true, 1, 0) := by
  simp [sidesMeet_iff]

/-- The closed ranges of these two sides have only the point `1` in common. -/
example : Set.Icc (squareGrid.x (0, 0)) (squareGrid.x (0, 0) + squareGrid.a (0, 0)) ∩
    Set.Icc (squareGrid.x (1, 0)) (squareGrid.x (1, 0) + squareGrid.a (1, 0)) = {1} := by
  simp

/-- The variant of `RectTiling.SidesMeet` in which two sides at the same height must overlap in an
interval of positive length. -/
def SidesOverlap {ι : Type*} (D : RectTiling ι) (σ τ : Bool × ι) : Prop :=
  D.sideHeight σ = D.sideHeight τ ∧ D.x σ.2 < D.x τ.2 + D.a τ.2 ∧ D.x τ.2 < D.x σ.2 + D.a σ.2

/-- The height and endpoint tests for two sides to overlap. -/
theorem sidesOverlap_iff {ι : Type*} {D : RectTiling ι} {σ τ : Bool × ι} :
    SidesOverlap D σ τ ↔ D.sideHeight σ = D.sideHeight τ ∧
      D.x σ.2 < D.x τ.2 + D.a τ.2 ∧ D.x τ.2 < D.x σ.2 + D.a σ.2 := Iff.rfl

/-- With this variant, sides of the `2 × 2` grid are linked only within a column. So each of the
three lines would carry at least two classes, and the top edge would not be a single vertex. -/
theorem column_eq_of_eqvGen_sidesOverlap {σ τ : Bool × Fin 2 × Fin 2}
    (h : Relation.EqvGen (SidesOverlap squareGrid) σ τ) : σ.2.1 = τ.2.1 := by
  induction h with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | rel σ τ h =>
    obtain ⟨-, h₁, h₂⟩ := sidesOverlap_iff.1 h
    simp only [grid_x, grid_a, mul_one] at h₁ h₂
    norm_cast at h₁ h₂
    omega

example : ¬ Relation.EqvGen (SidesOverlap squareGrid) (true, 0, 1) (true, 1, 1) := fun h => by
  simpa using column_eq_of_eqvGen_sidesOverlap h

end TauCeti.Examples.RectTilingGrid
