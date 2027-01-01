/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.SpanningTree
public import TauCeti.Combinatorics.Tiling.Rectangle.SmithNetwork
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.Tiling.Rectangle.IncMatrix
import TauCeti.Combinatorics.Tiling.Rectangle.SpanningTree

/-!
# The quarter turn of Moroń's squared rectangle

Moroń's rectangle has width `33` and height `32` and is tiled by nine squares of the pairwise
distinct sides `18, 15, 14, 10, 9, 8, 7, 4, 1`. This file turns it by a quarter turn, to width `32`
and height `33`, and counts the spanning trees of the Smith network of the turned tiling.

* The network has six segments (`segmentEquiv`), at the levels `0, 14, 18, 24, 25, 33`
  (`level_eq`). They are the vertical segments of Moroń's tiling before the turn.
* It has `64` spanning trees (`numSpanningTrees_smithNetwork`), and its spanning forests rooted at
  the top and the bottom edge have total weight `66` (`sum_rootedForests_smithNetwork`).
* The paths from the top to the bottom edge in the spanning trees cross the wire of a square
  downwards, net of upward crossings, as many times as twice the side of the square
  (`sum_pathCrossing_smithNetwork`).

The numbers `64` and `66` are twice the sides of the turned rectangle. In the table of Brooks,
Smith, Stone and Tutte the full sides of the rectangle are `66` and `64`: the turn exchanges the
count of spanning trees with that of forests rooted at the two edges.

## References

* R. L. Brooks, C. A. B. Smith, A. H. Stone and W. T. Tutte, *The dissection of rectangles
  into squares*, Duke Math. J. 7 (1940), 312–340, the table of §5.3, p. 324, order 9.
* S. E. Anderson, *Compound perfect squared squares of the order twenties*, arXiv:1303.0599, for
  the attribution of the rectangle to Z. Moroń (1925).
-/

public section

noncomputable section

open Finset Function SimpleGraph

namespace TauCeti.Examples.MoronQuarterTurn

open TauCeti RectTiling

/-! ### The tiling -/

/-- The tiling of the rectangle `[0, 32) × [0, 33)` by nine squares. -/
def tiling : RectTiling (Fin 9) where
  W := 32
  H := 33
  x := ![14, 17, 10, 9, 0, 10, 0, 9, 0]
  y := ![0, 18, 18, 25, 0, 14, 14, 24, 24]
  a := ![18, 15, 7, 8, 14, 4, 10, 1, 9]
  b := ![18, 15, 7, 8, 14, 4, 10, 1, 9]
  W_pos := by norm_num
  H_pos := by norm_num
  a_pos := by simp [Fin.forall_fin_succ]
  b_pos := by simp [Fin.forall_fin_succ]
  pairwise_disjoint := by
    intro i j hij
    rw [onFun, Set.disjoint_prod, Set.Ico_disjoint_Ico, Set.Ico_disjoint_Ico]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num
  iUnion_eq := by
    ext ⟨s, t⟩
    simp only [Set.mem_iUnion, Fin.exists_fin_succ, Set.mem_prod, Set.mem_Ico,
      Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff, or_false]
    grind

/-- The width of the rectangle. -/
@[simp] theorem tiling_W : tiling.W = 32 := (rfl)

/-- The height of the rectangle. -/
@[simp] theorem tiling_H : tiling.H = 33 := (rfl)

/-- The left coordinates of the nine squares. -/
@[simp] theorem tiling_x : tiling.x = ![14, 17, 10, 9, 0, 10, 0, 9, 0] := (rfl)

/-- The bottom coordinates of the nine squares. -/
@[simp] theorem tiling_y : tiling.y = ![0, 18, 18, 25, 0, 14, 14, 24, 24] := (rfl)

/-- The widths of the nine squares. -/
@[simp] theorem tiling_a : tiling.a = ![18, 15, 7, 8, 14, 4, 10, 1, 9] := (rfl)

/-- The nine tiles are squares. -/
@[simp] theorem tiling_b : tiling.b = tiling.a := (rfl)

/-- The rectangle is perfect: its nine squares have pairwise distinct sides. -/
theorem injective_tiling_a : Injective tiling.a := by
  intro i j
  rw [tiling_a]
  fin_cases i <;> fin_cases j <;> norm_num

/-! ### The six segments -/

/-- The number of the segment carrying a side, the segments being numbered upwards. -/
private def sideIndex (σ : Bool × Fin 9) : Fin 6 :=
  if σ.1 then ![2, 5, 4, 5, 1, 2, 3, 4, 5] σ.2 else ![0, 2, 2, 4, 0, 1, 1, 3, 3] σ.2

/-- A side of each segment that meets all the other sides of the segment. -/
private def mainSide : Fin 6 → Bool × Fin 9 :=
  ![(false, 0), (true, 4), (true, 0), (true, 6), (true, 2), (true, 3)]

private theorem sideHeight_eq (σ : Bool × Fin 9) :
    tiling.sideHeight σ = ![0, 14, 18, 24, 25, 33] (sideIndex σ) := by
  obtain ⟨_ | _, i⟩ := σ <;> fin_cases i <;> norm_num [sideIndex]

private theorem injective_levels : Injective (![0, 14, 18, 24, 25, 33] : Fin 6 → ℝ) := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num

private theorem sidesMeet_mainSide (σ : Bool × Fin 9) :
    tiling.SidesMeet (mainSide (sideIndex σ)) σ := by
  rw [sidesMeet_iff, sideHeight_eq, sideHeight_eq]
  obtain ⟨_ | _, i⟩ := σ <;> fin_cases i <;> norm_num [sideIndex, mainSide]

/-- The six segments of the tiling, numbered upwards. -/
def segmentEquiv : tiling.SmithVertex ≃ Fin 6 :=
  tiling.smithVertexEquivOfSideHeight sideIndex mainSide ![0, 14, 18, 24, 25, 33] sideHeight_eq
    injective_levels sidesMeet_mainSide (by unfold LeftInverse; decide)

/-- The numbers of the segments carrying the top sides of the nine squares. -/
@[simp] theorem segmentEquiv_topOf (i : Fin 9) :
    segmentEquiv (tiling.topOf i) = ![2, 5, 4, 5, 1, 2, 3, 4, 5] i := by
  simp [segmentEquiv, sideIndex]

/-- The numbers of the segments carrying the bottom sides of the nine squares. -/
@[simp] theorem segmentEquiv_bottomOf (i : Fin 9) :
    segmentEquiv (tiling.bottomOf i) = ![0, 2, 2, 4, 0, 1, 1, 3, 3] i := by
  simp [segmentEquiv, sideIndex]

/-- The levels of the six segments. -/
theorem level_eq (p : tiling.SmithVertex) :
    tiling.level p = ![0, 14, 18, 24, 25, 33] (segmentEquiv p) :=
  tiling.level_eq_apply_smithVertexEquiv sideHeight_eq _ _ _ p

/-! ### Spanning trees and forests -/

section SpanningTrees

variable [DecidableRel tiling.smithNetwork.graph.Adj]

/-- The total weight of the spanning trees of the Smith network is `64`, twice the width of the
turned rectangle. -/
theorem sum_forestWeight_edgeCond_smithNetwork :
    ∑ T ∈ tiling.smithNetwork.graph.spanningTrees, forestWeight tiling.smithNetwork.edgeCond T =
      64 := by
  rw [tiling.sum_forestWeight_edgeCond_smithNetwork_eq_intCast_det (fun i => by simp) segmentEquiv
    (Fin.succ_injective 5) (Fin.range_succ 5)]
  simp only [submatrix_tileIncMatrix_symm, segmentEquiv_topOf, segmentEquiv_bottomOf]
  exact_mod_cast (by decide +kernel : _ = (64 : ℤ))

/-- The Smith network has `64` spanning trees. -/
theorem numSpanningTrees_smithNetwork : tiling.smithNetwork.graph.numSpanningTrees = 64 := by
  have h := tiling.sum_forestWeight_edgeCond_smithNetwork_eq_numSpanningTrees (fun i => by simp)
    injective_tiling_a
  rw [sum_forestWeight_edgeCond_smithNetwork] at h
  exact_mod_cast h.symm

/-- The spanning forests of the Smith network rooted at the top and the bottom edge have total
weight `66`, twice the height of the turned rectangle. -/
theorem sum_rootedForests_smithNetwork :
    ∑ F ∈ tiling.smithNetwork.graph.rootedForests {tiling.topOf 1, tiling.bottomOf 0},
      forestWeight tiling.smithNetwork.edgeCond F = 66 := by
  rw [tiling.sum_rootedForests_smithNetwork (by norm_num) (by simp),
    sum_forestWeight_edgeCond_smithNetwork, tiling_W, tiling_H]
  norm_num

/-- **Full sides.** Add up over the spanning trees of the Smith network the signed crossings of the
wire of a square by the path from the top to the bottom edge, a downward crossing counting `1` and
an upward one `-1`. The total is twice the side of the square. -/
theorem sum_pathCrossing_smithNetwork (i : Fin 9) :
    ((∑ T ∈ tiling.smithNetwork.graph.spanningTrees, pathCrossing T (tiling.topOf 1)
      (tiling.bottomOf 0) (tiling.topOf i) (tiling.bottomOf i) : ℤ) : ℝ) = 2 * tiling.a i := by
  have h := tiling.a_mul_numSpanningTrees_eq_sum_pathCrossing_mul_W (fun i => by simp)
    injective_tiling_a (i₀ := 1) (j₀ := 0) (by norm_num) (by simp) i
  rw [numSpanningTrees_smithNetwork, tiling_W] at h
  push_cast at h ⊢
  linarith

end SpanningTrees

end TauCeti.Examples.MoronQuarterTurn
