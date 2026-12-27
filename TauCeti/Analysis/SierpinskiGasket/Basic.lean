/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.LinearAlgebra.AffineSpace.MidpointZero
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.Basic

/-!
# Corner contractions of the Sierpiński gasket

`corner` gives the three vertices of a unit equilateral triangle in `Plane`.
The half-scale similitudes `cellMap` form the iterated function system `sierpinskiIFS` whose
attractor is the Sierpiński gasket. The similarity law `sierpinskiIFS_isSimilarity` yields
exact distance scaling along arbitrary words (`dist_wordMap`). This file also records the Lipschitz
bound, injectivity, fixed corners, and agreement at shared edge midpoints; the fixed corners lie
in every attractor of the system (`corner_mem_of_isAttractor`).
-/

public section

noncomputable section

namespace TauCeti.SierpinskiGasket

/-- The Euclidean plane used for the Sierpiński gasket. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The three corners `(0, 0)`, `(1, 0)`, and `(1 / 2, √3 / 2)` of the unit equilateral
triangle, in that order. -/
def corner : Fin 3 → Plane :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2]]

/-- The first corner is the origin. -/
theorem corner_zero : corner 0 = WithLp.toLp 2 ![0, 0] := by
  rfl

/-- The second corner has coordinates `(1, 0)`. -/
theorem corner_one : corner 1 = WithLp.toLp 2 ![1, 0] := by
  rfl

/-- The third corner has coordinates `(1 / 2, √3 / 2)`. -/
theorem corner_two : corner 2 = WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2] := by
  rfl

/-- The first coordinate of each corner, in vertex order. -/
@[simp]
theorem corner_apply_zero (i : Fin 3) : corner i 0 = ![0, 1, 1 / 2] i := by
  fin_cases i <;> simp [corner, PiLp.toLp_apply]

/-- The second coordinate of each corner, in vertex order. -/
@[simp]
theorem corner_apply_one (i : Fin 3) : corner i 1 = ![0, 0, Real.sqrt 3 / 2] i := by
  fin_cases i <;> simp [corner, PiLp.toLp_apply]

/-- The triangle of the corners is equilateral, with sides of length `1`. -/
theorem dist_corner {i j : Fin 3} (hij : i ≠ j) : dist (corner i) (corner j) = 1 := by
  have h3 : (√3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_one]
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | norm_num [corner_apply_zero, corner_apply_one, Real.dist_eq, h3]

/-- The three corners are distinct: their first coordinates are `0`, `1` and `1 / 2`. -/
theorem corner_injective : Function.Injective corner := fun i j h ↦ by
  have h0 := congrArg (· 0) h
  fin_cases i <;> fin_cases j <;> norm_num [corner_apply_zero] at h0 <;> rfl

/-- The similarity centered at `corner i` with scale `1 / 2`. -/
def cellMap (i : Fin 3) : Plane → Plane :=
  AffineMap.homothety (corner i) (1 / 2 : ℝ)

/-- Applying `cellMap i` takes the midpoint with `corner i`. -/
@[simp]
theorem cellMap_apply (i : Fin 3) (x : Plane) : cellMap i x = midpoint ℝ (corner i) x :=
  homothety_one_half (corner i) x

/-- Each `cellMap i` halves the distance between two points. -/
theorem dist_cellMap (i : Fin 3) (x y : Plane) :
    dist (cellMap i x) (cellMap i y) = dist x y / 2 := by
  have h : (0 : ℝ) ≤ 1 / 2 := by positivity
  rw [cellMap, dist_homothety, Real.norm_of_nonneg h]
  ring

/-- Each `cellMap i` is Lipschitz with constant `1 / 2`. -/
theorem lipschitzWith_cellMap (i : Fin 3) : LipschitzWith (1 / 2) (cellMap i) := by
  have h : ‖(1 / 2 : ℝ)‖₊ = (1 / 2 : NNReal) := by
    apply NNReal.eq
    norm_num [Real.norm_eq_abs]
  rw [cellMap, ← h]
  exact lipschitzWith_homothety (corner i) (1 / 2 : ℝ)

/-- Each `cellMap i` is injective because its scale is nonzero. -/
theorem cellMap_injective (i : Fin 3) : Function.Injective (cellMap i) :=
  AffineMap.homothety_injective (corner i) (by norm_num)

/-- The corner `corner i` is fixed by `cellMap i`. -/
theorem isFixedPt_cellMap (i : Fin 3) : Function.IsFixedPt (cellMap i) (corner i) :=
  (cellMap_apply i (corner i)).trans (midpoint_self ℝ (corner i))

/-- The two maps send each other’s corners to the same edge midpoint. -/
theorem cellMap_corner_comm (i j : Fin 3) : cellMap i (corner j) = cellMap j (corner i) := by
  simpa only [cellMap_apply] using midpoint_comm (R := ℝ) (corner i) (corner j)

/-- The Sierpiński system: the three maps `cellMap i`, each with ratio `1 / 2`. -/
def sierpinskiIFS : IFS (Fin 3) Plane where
  toFun := cellMap
  ratio _ := 1 / 2
  ratio_pos _ := by norm_num
  ratio_lt_one _ := by norm_num
  lipschitz := lipschitzWith_cellMap

/-- The maps of the Sierpiński system are the cell maps. -/
@[simp]
theorem sierpinskiIFS_apply (i : Fin 3) : sierpinskiIFS i = cellMap i :=
  (rfl)

/-- Every map of the Sierpiński system has ratio `1 / 2`. -/
@[simp]
theorem sierpinskiIFS_ratio (i : Fin 3) : sierpinskiIFS.ratio i = 1 / 2 :=
  (rfl)

/-- The Sierpiński system is a similarity system with common ratio one half. -/
theorem sierpinskiIFS_isSimilarity : sierpinskiIFS.IsSimilarity where
  dist_image i x y := by
    rw [sierpinskiIFS_apply, dist_cellMap, sierpinskiIFS_ratio]
    simp [div_eq_mul_inv, mul_comm]

/-- A word of length `m` scales distances by `1 / 2 ^ m`. -/
theorem dist_wordMap (w : List (Fin 3)) (x y : Plane) :
    dist (sierpinskiIFS.wordMap w x) (sierpinskiIFS.wordMap w y) = dist x y / 2 ^ w.length := by
  have ratio : (sierpinskiIFS.wordRatio w : ℝ) = 1 / 2 ^ w.length := by
    conv_lhs => rw [← List.ofFn_get w, IFS.wordRatio_ofFn]
    simp [sierpinskiIFS_ratio]
  rw [sierpinskiIFS_isSimilarity.dist_wordMap, ratio, one_div, inv_mul_eq_div]

/-- The composite of the cell maps along every word is injective. -/
theorem wordMap_injective (w : List (Fin 3)) : Function.Injective (sierpinskiIFS.wordMap w) :=
  sierpinskiIFS.wordMap_injective (fun i ↦ by rw [sierpinskiIFS_apply]; exact cellMap_injective i) w

/-- A constant word fixes the corresponding corner. -/
@[simp]
theorem wordMap_replicate_corner (m : ℕ) (i : Fin 3) :
    sierpinskiIFS.wordMap (List.replicate m i) (corner i) = corner i :=
  (sierpinskiIFS.isFixedPt_wordMap_replicate (i := i) (isFixedPt_cellMap i) m).eq

/-- Each corner lies in every attractor of the Sierpiński system, as the fixed point of its
cell map. -/
theorem corner_mem_of_isAttractor {K : Set Plane} (hK : sierpinskiIFS.IsAttractor K)
    (i : Fin 3) : corner i ∈ K :=
  hK.mem_of_isFixedPt (i := i) (isFixedPt_cellMap i)

end TauCeti.SierpinskiGasket
