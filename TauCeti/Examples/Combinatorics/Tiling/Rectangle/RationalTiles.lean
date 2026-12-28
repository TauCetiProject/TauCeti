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
import TauCeti.Combinatorics.Tiling.Rectangle.Resistance

/-!
# A square tiled by four rectangles of rational aspect ratio

The square of side `2` is tiled by four rectangles whose ratios of width to height are `3 / 2`,
`1 / 4`, `1 / 2` and `1` (`aspectRatio_tiling`). This file computes its Smith network, a triangle.

* The network has three segments (`segmentEquiv`), at the levels `0, 1, 2` (`level_eq`). Two tiles
  are parallel wires between the upper two, so the conductances are `3 / 2`, `3 / 2` and `1 / 4`
  (`smithNetwork_cond_segmentEquiv_symm`).
* The spanning trees have total weight `3` (`sum_prod_edgeCond_smithNetwork`).
* The effective resistance between the top and the bottom edge is `1`, the ratio of height to
  width of the square (`effResistance_smithNetwork`).

## References

* R. L. Brooks, C. A. B. Smith, A. H. Stone and W. T. Tutte, *The dissection of rectangles
  into squares*, Duke Math. J. 7 (1940), 312–340, §10.1, p. 339, for tilings by rectangles.
-/

public section

noncomputable section

open Finset Function SimpleGraph

namespace TauCeti.Examples.RationalTiles

open TauCeti RectTiling

/-- The tiling of the square `[0, 2) × [0, 2)` by four rectangles. -/
def tiling : RectTiling (Fin 4) where
  W := 2
  H := 2
  x := ![0, 3 / 2, 0, 1 / 2]
  y := ![0, 0, 1, 1]
  a := ![3 / 2, 1 / 2, 1 / 2, 1]
  b := ![1, 2, 1, 1]
  W_pos := two_pos
  H_pos := two_pos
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

/-- The width of the square. -/
@[simp] theorem tiling_W : tiling.W = 2 := (rfl)

/-- The height of the square. -/
@[simp] theorem tiling_H : tiling.H = 2 := (rfl)

/-- The left coordinates of the four tiles. -/
@[simp] theorem tiling_x : tiling.x = ![0, 3 / 2, 0, 1 / 2] := (rfl)

/-- The bottom coordinates of the four tiles. -/
@[simp] theorem tiling_y : tiling.y = ![0, 0, 1, 1] := (rfl)

/-- The widths of the four tiles. -/
@[simp] theorem tiling_a : tiling.a = ![3 / 2, 1 / 2, 1 / 2, 1] := (rfl)

/-- The heights of the four tiles. -/
@[simp] theorem tiling_b : tiling.b = ![1, 2, 1, 1] := (rfl)

/-- The ratios of width to height of the four tiles. -/
theorem aspectRatio_tiling : tiling.aspectRatio = ![3 / 2, 1 / 4, 1 / 2, 1] := by
  ext i
  fin_cases i <;> norm_num

/-! ### The three segments -/

/-- The number of the segment carrying a side, the segments being numbered upwards. -/
private def sideIndex (σ : Bool × Fin 4) : Fin 3 :=
  if σ.1 then ![1, 2, 2, 2] σ.2 else ![0, 0, 1, 1] σ.2

/-- A side of each segment that meets all the other sides of the segment. -/
private def mainSide : Fin 3 → Bool × Fin 4 :=
  ![(false, 0), (true, 0), (true, 3)]

private theorem sideHeight_eq (σ : Bool × Fin 4) :
    tiling.sideHeight σ = ![0, 1, 2] (sideIndex σ) := by
  obtain ⟨_ | _, i⟩ := σ <;> fin_cases i <;> norm_num [sideIndex]

private theorem injective_levels : Injective (![0, 1, 2] : Fin 3 → ℝ) := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num

private theorem sidesMeet_mainSide (σ : Bool × Fin 4) :
    tiling.SidesMeet (mainSide (sideIndex σ)) σ := by
  rw [sidesMeet_iff, sideHeight_eq, sideHeight_eq]
  obtain ⟨_ | _, i⟩ := σ <;> fin_cases i <;> norm_num [sideIndex, mainSide]

/-- The three segments of the tiling, numbered upwards. -/
def segmentEquiv : tiling.SmithVertex ≃ Fin 3 :=
  tiling.smithVertexEquiv sideIndex mainSide
    (fun σ τ h => injective_levels <| by
      rw [← sideHeight_eq, ← sideHeight_eq, (tiling.sidesMeet_iff.1 h).1])
    (fun σ => tiling.segment_eq_of_sidesMeet (sidesMeet_mainSide σ))
    (by unfold LeftInverse; decide)

/-- The numbers of the segments carrying the top sides of the four tiles. -/
@[simp] theorem segmentEquiv_topOf (i : Fin 4) :
    segmentEquiv (tiling.topOf i) = ![1, 2, 2, 2] i := by
  simp [segmentEquiv, sideIndex]

/-- The numbers of the segments carrying the bottom sides of the four tiles. -/
@[simp] theorem segmentEquiv_bottomOf (i : Fin 4) :
    segmentEquiv (tiling.bottomOf i) = ![0, 0, 1, 1] i := by
  simp [segmentEquiv, sideIndex]

/-- The levels of the three segments. -/
theorem level_eq (p : tiling.SmithVertex) : tiling.level p = ![0, 1, 2] (segmentEquiv p) := by
  obtain ⟨σ, rfl⟩ := tiling.segment_surjective p
  simp [segmentEquiv, sideHeight_eq]

/-! ### The Smith network -/

/-- The conductances of the Smith network, the segments being numbered upwards. The two upper
segments are joined by two parallel wires, of conductances `1 / 2` and `1`. -/
theorem smithNetwork_cond_segmentEquiv_symm (k l : Fin 3) :
    tiling.smithNetwork.cond (segmentEquiv.symm k) (segmentEquiv.symm l) =
      !![0, 3 / 2, 1 / 4; 3 / 2, 0, 3 / 2; 1 / 4, 3 / 2, 0] k l := by
  simp only [smithNetwork_cond, smithCond_def, downwardCond_def, Equiv.eq_symm_apply,
    segmentEquiv_topOf, segmentEquiv_bottomOf, aspectRatio_tiling, sum_filter, Fin.sum_univ_four]
  fin_cases k <;> fin_cases l <;> norm_num [Fin.ext_iff]

/-- The total weight of the spanning trees of the Smith network is `3`. -/
theorem sum_prod_edgeCond_smithNetwork [DecidableRel tiling.smithNetwork.graph.Adj] :
    ∑ T ∈ tiling.smithNetwork.graph.spanningTrees, ∏ e ∈ T, tiling.smithNetwork.edgeCond e =
      3 := by
  have h : (tiling.tileIncMatrix ℝ).submatrix id (segmentEquiv.symm ∘ Fin.succ) =
      !![1, 0; 0, 1; -1, 1; -1, 1] := by
    ext i j
    simp only [submatrix_tileIncMatrix_symm, segmentEquiv_topOf, segmentEquiv_bottomOf]
    fin_cases i <;> fin_cases j <;> norm_num [Fin.ext_iff]
  rw [tiling.sum_prod_edgeCond_smithNetwork_eq_det segmentEquiv (Fin.succ_injective 2)
    (Fin.range_succ 2), h, aspectRatio_tiling, Matrix.det_fin_two]
  norm_num [Matrix.mul_apply, Fin.sum_univ_four]

/-- The effective resistance between the top and the bottom edge is `1`. -/
theorem effResistance_smithNetwork :
    tiling.smithNetwork.effResistance (segmentEquiv.symm 2) (segmentEquiv.symm 0) = 1 := by
  have h2 : segmentEquiv.symm 2 = tiling.topOf 3 := by simp [Equiv.symm_apply_eq]
  have h0 : segmentEquiv.symm 0 = tiling.bottomOf 0 := by simp [Equiv.symm_apply_eq]
  rw [h2, h0, tiling.effResistance_smithNetwork (by norm_num) (by simp), tiling_H, tiling_W,
    div_self two_ne_zero]

end TauCeti.Examples.RationalTiles
