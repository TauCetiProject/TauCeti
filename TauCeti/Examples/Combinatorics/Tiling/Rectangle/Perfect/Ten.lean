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
# Moroń's squared rectangle with sides 65 and 47

The rectangle of width `65` and height `47` is tiled by ten squares of the pairwise distinct sides
`25, 24, 23, 22, 19, 17, 11, 6, 5, 3`. This file constructs the tiling and counts the spanning trees
of its Smith network.

* The network has six segments (`segmentEquiv`), at the levels `0, 19, 22, 24, 30, 47`
  (`level_eq`).
* It has `130` spanning trees (`numSpanningTrees_smithNetwork`), and its spanning forests rooted at
  the top and the bottom edge have total weight `94` (`sum_rootedForests_smithNetwork`).
* The paths from the top to the bottom edge in the spanning trees cross the wire of a square
  downwards, net of upward crossings, as many times as twice the side of the square
  (`sum_pathCrossing_smithNetwork`).

So the full sides of the rectangle in the sense of Brooks, Smith, Stone and Tutte, `130` and `94`,
are twice its sides.

## References

* R. L. Brooks, C. A. B. Smith, A. H. Stone and W. T. Tutte, *The dissection of rectangles
  into squares*, Duke Math. J. 7 (1940), 312–340, the table of §5.3, p. 324, order 10.
* S. E. Anderson, *Compound perfect squared squares of the order twenties*, arXiv:1303.0599, for
  the attribution of the rectangle to Z. Moroń.
-/

public section

noncomputable section

open Finset Function SimpleGraph

namespace TauCeti.Examples.PerfectOrderTen

open TauCeti RectTiling

/-! ### The tiling -/

/-- The tiling of the rectangle `[0, 65) × [0, 47)` by ten squares. -/
def tiling : RectTiling (Fin 10) where
  W := 65
  H := 47
  x := ![0, 22, 41, 22, 25, 36, 0, 36, 42, 25]
  y := ![0, 0, 0, 19, 19, 19, 22, 24, 24, 30]
  a := ![22, 19, 24, 3, 11, 5, 25, 6, 23, 17]
  b := ![22, 19, 24, 3, 11, 5, 25, 6, 23, 17]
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
@[simp] theorem tiling_W : tiling.W = 65 := (rfl)

/-- The height of the rectangle. -/
@[simp] theorem tiling_H : tiling.H = 47 := (rfl)

/-- The left coordinates of the ten squares. -/
@[simp] theorem tiling_x : tiling.x = ![0, 22, 41, 22, 25, 36, 0, 36, 42, 25] := (rfl)

/-- The bottom coordinates of the ten squares. -/
@[simp] theorem tiling_y : tiling.y = ![0, 0, 0, 19, 19, 19, 22, 24, 24, 30] := (rfl)

/-- The widths of the ten squares. -/
@[simp] theorem tiling_a : tiling.a = ![22, 19, 24, 3, 11, 5, 25, 6, 23, 17] := (rfl)

/-- The ten tiles are squares. -/
@[simp] theorem tiling_b : tiling.b = tiling.a := (rfl)

/-- The rectangle is perfect: its ten squares have pairwise distinct sides. -/
theorem injective_tiling_a : Injective tiling.a := by
  intro i j
  rw [tiling_a]
  fin_cases i <;> fin_cases j <;> norm_num

/-! ### The six segments -/

/-- The number of the segment carrying a side, the segments being numbered upwards. -/
private def sideIndex (σ : Bool × Fin 10) : Fin 6 :=
  if σ.1 then ![2, 1, 3, 2, 4, 3, 5, 4, 5, 5] σ.2 else ![0, 0, 0, 1, 1, 1, 2, 3, 3, 4] σ.2

/-- A side of each segment that meets all the other sides of the segment. -/
private def mainSide : Fin 6 → Bool × Fin 10 :=
  ![(false, 1), (true, 1), (true, 0), (true, 2), (true, 4), (true, 9)]

private theorem sideHeight_eq (σ : Bool × Fin 10) :
    tiling.sideHeight σ = ![0, 19, 22, 24, 30, 47] (sideIndex σ) := by
  obtain ⟨_ | _, i⟩ := σ <;> fin_cases i <;> norm_num [sideIndex]

private theorem injective_levels : Injective (![0, 19, 22, 24, 30, 47] : Fin 6 → ℝ) := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num

private theorem sidesMeet_mainSide (σ : Bool × Fin 10) :
    tiling.SidesMeet (mainSide (sideIndex σ)) σ := by
  rw [sidesMeet_iff, sideHeight_eq, sideHeight_eq]
  obtain ⟨_ | _, i⟩ := σ <;> fin_cases i <;> norm_num [sideIndex, mainSide]

/-- The six segments of the tiling, numbered upwards. -/
def segmentEquiv : tiling.SmithVertex ≃ Fin 6 :=
  tiling.smithVertexEquivOfSideHeight sideIndex mainSide ![0, 19, 22, 24, 30, 47] sideHeight_eq
    injective_levels sidesMeet_mainSide (by unfold LeftInverse; decide)

/-- The numbers of the segments carrying the top sides of the ten squares. -/
@[simp] theorem segmentEquiv_topOf (i : Fin 10) :
    segmentEquiv (tiling.topOf i) = ![2, 1, 3, 2, 4, 3, 5, 4, 5, 5] i := by
  simp [segmentEquiv, sideIndex]

/-- The numbers of the segments carrying the bottom sides of the ten squares. -/
@[simp] theorem segmentEquiv_bottomOf (i : Fin 10) :
    segmentEquiv (tiling.bottomOf i) = ![0, 0, 0, 1, 1, 1, 2, 3, 3, 4] i := by
  simp [segmentEquiv, sideIndex]

/-- The levels of the six segments. -/
theorem level_eq (p : tiling.SmithVertex) :
    tiling.level p = ![0, 19, 22, 24, 30, 47] (segmentEquiv p) :=
  tiling.level_eq_apply_smithVertexEquiv sideHeight_eq _ _ _ p

/-! ### Spanning trees and forests -/

section SpanningTrees

variable [DecidableRel tiling.smithNetwork.graph.Adj]

/-- The total weight of the spanning trees of the Smith network is `130`, twice the width of the
rectangle. -/
theorem sum_forestWeight_edgeCond_smithNetwork :
    ∑ T ∈ tiling.smithNetwork.graph.spanningTrees, forestWeight tiling.smithNetwork.edgeCond T =
      130 := by
  rw [tiling.sum_forestWeight_edgeCond_smithNetwork_eq_intCast_det (fun i => by simp) segmentEquiv
    (Fin.succ_injective 5) (Fin.range_succ 5)]
  simp only [submatrix_tileIncMatrix_symm, segmentEquiv_topOf, segmentEquiv_bottomOf]
  exact_mod_cast (by decide +kernel : _ = (130 : ℤ))

/-- The Smith network has `130` spanning trees. -/
theorem numSpanningTrees_smithNetwork : tiling.smithNetwork.graph.numSpanningTrees = 130 := by
  have h := tiling.sum_forestWeight_edgeCond_smithNetwork_eq_numSpanningTrees (fun i => by simp)
    injective_tiling_a
  rw [sum_forestWeight_edgeCond_smithNetwork] at h
  exact_mod_cast h.symm

/-- The spanning forests of the Smith network rooted at the top and the bottom edge have total
weight `94`, twice the height of the rectangle. -/
theorem sum_rootedForests_smithNetwork :
    ∑ F ∈ tiling.smithNetwork.graph.rootedForests {tiling.topOf 9, tiling.bottomOf 0},
      forestWeight tiling.smithNetwork.edgeCond F = 94 := by
  rw [tiling.sum_rootedForests_smithNetwork (by norm_num) (by simp),
    sum_forestWeight_edgeCond_smithNetwork, tiling_W, tiling_H]
  norm_num

/-- **Full sides.** Add up over the spanning trees of the Smith network the signed crossings of the
wire of a square by the path from the top to the bottom edge, a downward crossing counting `1` and
an upward one `-1`. The total is twice the side of the square. -/
theorem sum_pathCrossing_smithNetwork (i : Fin 10) :
    ((∑ T ∈ tiling.smithNetwork.graph.spanningTrees, pathCrossing T (tiling.topOf 9)
      (tiling.bottomOf 0) (tiling.topOf i) (tiling.bottomOf i) : ℤ) : ℝ) = 2 * tiling.a i := by
  have h := tiling.a_mul_numSpanningTrees_eq_sum_pathCrossing_mul_W (fun i => by simp)
    injective_tiling_a (i₀ := 9) (j₀ := 0) (by norm_num) (by simp) i
  rw [numSpanningTrees_smithNetwork, tiling_W] at h
  push_cast at h ⊢
  linarith

end SpanningTrees

end TauCeti.Examples.PerfectOrderTen
