/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.SpanningTree
public import TauCeti.Combinatorics.Tiling.Rectangle.SmithNetwork
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.Tiling.Rectangle.Kirchhoff
import TauCeti.Combinatorics.Tiling.Rectangle.Resistance

/-!
# Moroń's squared rectangle

Moroń's rectangle has width `33` and height `32` and is tiled by nine squares of the pairwise
distinct sides `18, 15, 14, 10, 9, 8, 7, 4, 1`. This file constructs the tiling and computes its
Smith network.

* The network has six segments (`segmentEquiv`), at the levels `0, 15, 18, 22, 23, 32`
  (`level_segmentEquiv`), and nine wires of conductance `1`, no two of them parallel
  (`smithNetwork_cond_segmentEquiv`).
* The effective resistance between the top and the bottom edge is `32 / 33`
  (`effResistance_smithNetwork`), and the voltages of the unit current from the top to the bottom
  edge are `0, 5/11, 6/11, 2/3, 23/33, 32/33` (`voltage_smithNetwork`).
* There are `66` spanning trees (`numSpanningTrees_smithNetwork`) and `64` spanning forests rooted
  at the two edges (`card_rootedForests_smithNetwork`). The number of these forests that join a
  segment to the top edge is twice the level of the segment
  (`card_filter_rootedForests_smithNetwork`).
* The paths from the top to the bottom edge in the `66` spanning trees cross the wire of a square
  downwards, net of upward crossings, as many times as twice the side of the square
  (`sum_pathCrossing_smithNetwork`).

So `66` and `64`, twice the width and the height, are the full sides of the rectangle in the sense
of Brooks, Smith, Stone and Tutte: scaled by `2`, the sides of the rectangle and of its squares
count spanning trees and forests of the network.

## References

* R. L. Brooks, C. A. B. Smith, A. H. Stone and W. T. Tutte, *The dissection of rectangles
  into squares*, Duke Math. J. 7 (1940), 312–340, the table of §5.3, p. 324, order 9.
* S. E. Anderson, *Compound perfect squared squares of the order twenties*, arXiv:1303.0599, for
  the attribution of the rectangle to Z. Moroń (1925).
-/

public section

noncomputable section

open Finset Function SimpleGraph

namespace TauCeti.Examples.MoronRectangle

open TauCeti RectTiling ElectricalNetwork

/-! ### The tiling -/

/-- Moroń's tiling of the rectangle `[0, 33) × [0, 32)` by nine squares. -/
def tiling : RectTiling (Fin 9) where
  W := 33
  H := 32
  x := ![0, 18, 18, 25, 0, 14, 14, 24, 24]
  y := ![0, 0, 15, 15, 18, 18, 22, 22, 23]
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

/-- The width of Moroń's rectangle. -/
@[simp] theorem tiling_W : tiling.W = 33 := (rfl)

/-- The height of Moroń's rectangle. -/
@[simp] theorem tiling_H : tiling.H = 32 := (rfl)

/-- The left coordinates of the nine squares. -/
@[simp] theorem tiling_x : tiling.x = ![0, 18, 18, 25, 0, 14, 14, 24, 24] := (rfl)

/-- The bottom coordinates of the nine squares. -/
@[simp] theorem tiling_y : tiling.y = ![0, 0, 15, 15, 18, 18, 22, 22, 23] := (rfl)

/-- The widths of the nine squares. -/
@[simp] theorem tiling_a : tiling.a = ![18, 15, 7, 8, 14, 4, 10, 1, 9] := (rfl)

/-- The nine tiles are squares. -/
@[simp] theorem tiling_b : tiling.b = tiling.a := (rfl)

/-- Moroń's rectangle is perfect: its nine squares have pairwise distinct sides. -/
theorem injective_tiling_a : Injective tiling.a := by
  intro i j
  rw [tiling_a]
  fin_cases i <;> fin_cases j <;> norm_num

/-- The areas of the nine squares add up to `33 · 32 = 1056`. -/
example : ∑ i, tiling.a i ^ 2 = 1056 := by
  have h := tiling.sum_mul_eq_W_mul_H
  simp only [tiling_b, ← pow_two, tiling_W, tiling_H] at h
  rw [h]
  norm_num

/-! ### The six segments -/

/-- The number of the segment carrying a side, the segments being numbered upwards. -/
private def sideIndex (σ : Bool × Fin 9) : Fin 6 :=
  if σ.1 then ![2, 1, 3, 4, 5, 3, 5, 4, 5] σ.2 else ![0, 0, 1, 1, 2, 2, 3, 3, 4] σ.2

/-- A side of each segment that meets all the other sides of the segment. -/
private def mainSide : Fin 6 → Bool × Fin 9 :=
  ![(false, 0), (true, 1), (true, 0), (false, 6), (false, 8), (true, 6)]

private theorem sideHeight_eq (σ : Bool × Fin 9) :
    tiling.sideHeight σ = ![0, 15, 18, 22, 23, 32] (sideIndex σ) := by
  obtain ⟨_ | _, i⟩ := σ <;> fin_cases i <;> norm_num [sideIndex]

private theorem sidesMeet_mainSide (σ : Bool × Fin 9) :
    tiling.SidesMeet σ (mainSide (sideIndex σ)) := by
  rw [sidesMeet_iff, sideHeight_eq, sideHeight_eq]
  obtain ⟨_ | _, i⟩ := σ <;> fin_cases i <;> norm_num [sideIndex, mainSide]

private theorem segment_mainSide (σ : Bool × Fin 9) :
    tiling.segment (mainSide (sideIndex σ)) = tiling.segment σ :=
  (tiling.segment_eq_of_sidesMeet (sidesMeet_mainSide σ)).symm

private theorem sideIndex_mainSide (k : Fin 6) : sideIndex (mainSide k) = k := by
  revert k
  decide

private theorem level_segment_mainSide (k : Fin 6) :
    tiling.level (tiling.segment (mainSide k)) = ![0, 15, 18, 22, 23, 32] k := by
  rw [level_segment, sideHeight_eq, sideIndex_mainSide]

private theorem injective_levels :
    Injective (![0, 15, 18, 22, 23, 32] : Fin 6 → ℝ) := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- The six segments of Moroń's rectangle, numbered upwards. -/
def segmentEquiv : Fin 6 ≃ tiling.SmithVertex :=
  Equiv.ofBijective (fun k => tiling.segment (mainSide k))
    ⟨fun k l h => injective_levels <| by
        simpa only [level_segment_mainSide] using congrArg tiling.level h,
      fun p => by
        obtain ⟨σ, rfl⟩ := tiling.segment_surjective p
        exact ⟨sideIndex σ, segment_mainSide σ⟩⟩

private theorem segmentEquiv_sideIndex (σ : Bool × Fin 9) :
    segmentEquiv (sideIndex σ) = tiling.segment σ :=
  segment_mainSide σ

/-- The levels of the six segments. -/
@[simp] theorem level_segmentEquiv (k : Fin 6) :
    tiling.level (segmentEquiv k) = ![0, 15, 18, 22, 23, 32] k :=
  level_segment_mainSide k

/-- The segments carrying the top sides of the nine squares. -/
theorem topOf_eq (i : Fin 9) :
    tiling.topOf i = segmentEquiv (![2, 1, 3, 4, 5, 3, 5, 4, 5] i) := by
  simp [← segment_true, ← segmentEquiv_sideIndex, sideIndex]

/-- The segments carrying the bottom sides of the nine squares. -/
theorem bottomOf_eq (i : Fin 9) :
    tiling.bottomOf i = segmentEquiv (![0, 0, 1, 1, 2, 2, 3, 3, 4] i) := by
  simp [← segment_false, ← segmentEquiv_sideIndex, sideIndex]

/-! ### The Smith network -/

/-- The graph of the nine wires, on the six segments numbered upwards. -/
private def wireGraph : SimpleGraph (Fin 6) :=
  fromEdgeSet (({s(0, 1), s(0, 2), s(1, 3), s(1, 4), s(2, 3), s(2, 5), s(3, 4), s(3, 5),
    s(4, 5)} : Finset (Sym2 (Fin 6))) : Set (Sym2 (Fin 6)))

private instance : DecidableRel wireGraph.Adj :=
  inferInstanceAs (DecidableRel (fromEdgeSet _).Adj)

/-- The conductance between two segments is the number of squares between them. -/
private theorem smithCond_segmentEquiv (k l : Fin 6) :
    tiling.smithCond (segmentEquiv k) (segmentEquiv l) = if wireGraph.Adj k l then 1 else 0 := by
  have hcount (k l : Fin 6) : tiling.downwardCond (segmentEquiv k) (segmentEquiv l) =
      (#{i : Fin 9 | ![2, 1, 3, 4, 5, 3, 5, 4, 5] i = k ∧ ![0, 0, 1, 1, 2, 2, 3, 3, 4] i = l} :
        ℕ) := by
    simp_rw [downwardCond_def, topOf_eq, bottomOf_eq, segmentEquiv.injective.eq_iff,
      aspectRatio_apply, tiling_b, div_self (tiling.a_pos _).ne', sum_const, nsmul_one]
  rw [smithCond_def, hcount, hcount]
  norm_cast
  revert k l
  decide

/-- The conductances of the Smith network of Moroń's rectangle, the segments being numbered
upwards. The nine wires have conductance `1`, and no two of them are parallel. -/
theorem smithNetwork_cond_segmentEquiv (k l : Fin 6) :
    tiling.smithNetwork.cond (segmentEquiv k) (segmentEquiv l) =
      !![0, 1, 1, 0, 0, 0;
         1, 0, 0, 1, 1, 0;
         1, 0, 0, 1, 0, 1;
         0, 1, 1, 0, 1, 1;
         0, 1, 0, 1, 0, 1;
         0, 0, 1, 1, 1, 0] k l := by
  rw [smithNetwork_cond, smithCond_segmentEquiv]
  fin_cases k <;> fin_cases l <;>
    first | exact ite_eq_left (by decide) | exact ite_eq_right (by decide)

/-- Numbering the segments identifies `wireGraph` with the graph of the Smith network. -/
private def wireIso : wireGraph ≃g tiling.smithNetwork.graph where
  toEquiv := segmentEquiv
  map_rel_iff' {k l} := by
    rw [graph_adj, smithNetwork_cond, smithCond_segmentEquiv, segmentEquiv.injective.ne_iff]
    split_ifs with h
    · simp [h, h.ne]
    · simp [h]

/-- The top edge of the rectangle carries the tile of side `10`. -/
private theorem segmentEquiv_five : segmentEquiv 5 = tiling.topOf 6 := (topOf_eq 6).symm

/-- The bottom edge of the rectangle carries the tile of side `18`. -/
private theorem segmentEquiv_zero : segmentEquiv 0 = tiling.bottomOf 0 := (bottomOf_eq 0).symm

/-- The effective resistance between the top and the bottom edge is `32 / 33`, the height of the
rectangle over its width. -/
theorem effResistance_smithNetwork :
    tiling.smithNetwork.effResistance (segmentEquiv 5) (segmentEquiv 0) = 32 / 33 := by
  rw [segmentEquiv_five, segmentEquiv_zero, tiling.effResistance_smithNetwork (by norm_num)
    (by simp), tiling_H, tiling_W]

/-- The levels are `33` times the voltages of the unit current from the top to the bottom edge. -/
private theorem level_eq (p : tiling.SmithVertex) : tiling.level p =
    33 * tiling.smithNetwork.voltage (segmentEquiv 5) (segmentEquiv 0) p := by
  rw [segmentEquiv_five, segmentEquiv_zero, ← tiling_W]
  exact tiling.level_eq_mul_voltage (by norm_num) (by simp) p

/-- The voltages of the unit current from the top to the bottom edge, at the six segments
numbered upwards. -/
theorem voltage_smithNetwork (k : Fin 6) :
    tiling.smithNetwork.voltage (segmentEquiv 5) (segmentEquiv 0) (segmentEquiv k) =
      ![0, 5 / 11, 6 / 11, 2 / 3, 23 / 33, 32 / 33] k := by
  refine mul_left_cancel₀ (by norm_num : (33 : ℝ) ≠ 0) ?_
  rw [← level_eq, level_segmentEquiv]
  fin_cases k <;> norm_num

/-! ### Spanning trees and forests -/

section SpanningTrees

variable [DecidableRel tiling.smithNetwork.graph.Adj]

/-- The Smith network has nine edges, one for each square. -/
theorem card_edgeFinset_smithNetwork : #tiling.smithNetwork.graph.edgeFinset = 9 := by
  rw [← wireIso.card_edgeFinset_eq]
  decide

/-- **The number of spanning trees.** The Smith network of Moroń's rectangle has `66` spanning
trees, twice the width of the rectangle. -/
theorem numSpanningTrees_smithNetwork : tiling.smithNetwork.graph.numSpanningTrees = 66 := by
  rw [← wireIso.numSpanningTrees_eq, ← Nat.cast_inj (R := ℤ),
    ← wireGraph.det_submatrix_lapMatrix_eq_numSpanningTrees ℤ 5]
  decide +kernel

/-- Every wire has conductance `1`, so sets of wires have weight `1`. -/
private theorem prod_edgeCond_eq_one {F : Finset (Sym2 tiling.SmithVertex)}
    (hF : F ⊆ tiling.smithNetwork.graph.edgeFinset) :
    ∏ e ∈ F, tiling.smithNetwork.edgeCond e = 1 := by
  refine prod_eq_one fun e he => ?_
  have h := mem_edgeFinset.1 (hF he)
  induction e with | _ p q
  obtain ⟨k, rfl⟩ := segmentEquiv.surjective p
  obtain ⟨l, rfl⟩ := segmentEquiv.surjective q
  rw [edgeCond_mk, smithNetwork_cond, smithCond_segmentEquiv,
    ite_eq_left (wireIso.map_rel_iff.1 (mem_edgeSet _ |>.1 h))]

/-- The total weight of the spanning trees is their number, `66`. -/
theorem sum_prod_edgeCond_smithNetwork :
    ∑ T ∈ tiling.smithNetwork.graph.spanningTrees, ∏ e ∈ T, tiling.smithNetwork.edgeCond e =
      66 := by
  rw [sum_congr rfl fun T hT => prod_edgeCond_eq_one (mem_spanningTrees.1 hT).1, sum_const,
    ← numSpanningTrees_def, numSpanningTrees_smithNetwork]
  norm_num

/-- **Forests and levels.** The number of spanning forests rooted at the top and the bottom edge
that join a segment to the top edge is twice the level of the segment. -/
theorem card_filter_rootedForests_smithNetwork (p : tiling.SmithVertex) :
    (#{F ∈ tiling.smithNetwork.graph.rootedForests {segmentEquiv 5, segmentEquiv 0} |
      (fromEdgeSet ((F : Finset (Sym2 tiling.SmithVertex)) :
        Set (Sym2 tiling.SmithVertex))).Reachable p (segmentEquiv 5)} : ℝ) =
      2 * tiling.level p := by
  have h := tiling.smithNetwork.voltage_eq_sum_rootedForests_div
    (segmentEquiv.injective.ne (by decide : (5 : Fin 6) ≠ 0)) p
  rw [sum_prod_edgeCond_smithNetwork, sum_congr rfl fun F hF =>
    prod_edgeCond_eq_one (mem_rootedForests.1 (mem_filter.1 hF).1).1, sum_const, nsmul_one] at h
  rw [level_eq, h]
  ring

/-- There are `64` spanning forests rooted at the top and the bottom edge, twice the height of
the rectangle. -/
theorem card_rootedForests_smithNetwork :
    #(tiling.smithNetwork.graph.rootedForests {segmentEquiv 5, segmentEquiv 0}) = 64 := by
  have h := card_filter_rootedForests_smithNetwork (segmentEquiv 5)
  rw [filter_true_of_mem fun _ _ => .rfl, level_segmentEquiv] at h
  norm_num at h
  exact_mod_cast h

/-- **Kirchhoff's count.** Add up over the `66` spanning trees the signed crossings of the wire of
a square by the path from the top to the bottom edge, a downward crossing counting `1` and an
upward one `-1`. The total is twice the side of the square. -/
theorem sum_pathCrossing_smithNetwork (i : Fin 9) :
    ((∑ T ∈ tiling.smithNetwork.graph.spanningTrees, pathCrossing T (segmentEquiv 5)
      (segmentEquiv 0) (tiling.topOf i) (tiling.bottomOf i) : ℤ) : ℝ) = 2 * tiling.a i := by
  have h := tiling.smithNetwork.sum_prod_edgeCond_mul_pathCrossing (segmentEquiv 5)
    (segmentEquiv 0) (tiling.topOf i) (tiling.bottomOf i)
  have hone {F : Finset (Sym2 tiling.SmithVertex)}
      (hF : F ∈ tiling.smithNetwork.graph.rootedForests {segmentEquiv 5, segmentEquiv 0}) :=
    prod_edgeCond_eq_one (mem_rootedForests.1 hF).1
  have hcond : tiling.smithNetwork.cond (tiling.topOf i) (tiling.bottomOf i) = 1 := by
    rw [← edgeCond_mk, ← prod_singleton tiling.smithNetwork.edgeCond, prod_edgeCond_eq_one]
    simp
  rw [sum_congr rfl fun T hT => by rw [prod_edgeCond_eq_one (mem_spanningTrees.1 hT).1, one_mul],
    sum_congr rfl fun F hF => hone (mem_filter.1 hF).1,
    sum_congr rfl fun F hF => hone (mem_filter.1 hF).1, sum_const, sum_const, nsmul_one, nsmul_one,
    card_filter_rootedForests_smithNetwork, card_filter_rootedForests_smithNetwork, hcond,
    level_topOf, level_bottomOf, tiling_b] at h
  push_cast
  rw [h]
  ring

/-- One square, of side `9`, joins the top edge to the segment at level `23`; the signed crossings
of its wire over the `66` spanning trees add up to `18`. -/
example : ∑ T ∈ tiling.smithNetwork.graph.spanningTrees, pathCrossing T (segmentEquiv 5)
    (segmentEquiv 0) (segmentEquiv 5) (segmentEquiv 4) = 18 := by
  have h := sum_pathCrossing_smithNetwork 8
  rw [topOf_eq, bottomOf_eq, tiling_a] at h
  norm_num at h
  exact_mod_cast h

end SpanningTrees

end TauCeti.Examples.MoronRectangle
