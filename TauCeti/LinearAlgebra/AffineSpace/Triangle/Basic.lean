/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Centroid
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# Centered triangles

Two independent vectors together with the negative of their sum form an affine triangle.
In any affine triangle the centroid misses every line through two vertices.

Adapted from `Mei/Geometry/Affine/Triangle/Basic.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

namespace LinearIndependent

variable {𝕜 V : Type*} [Field 𝕜] [NeZero (3 : 𝕜)] [AddCommGroup V] [Module 𝕜 V]

/-- Two independent vectors and the negative of their sum are affinely independent
in characteristic different from three. -/
theorem affineIndependent_centeredTriangle {u v : V} (huv : LinearIndependent 𝕜 ![u, v]) :
    AffineIndependent 𝕜 ![u, v, -u - v] := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hs
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hs
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hw hs
  have hzero : ∑ j : Fin 2, ![w 0 - w 2, w 1 - w 2] j • ![u, v] j = 0 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    convert hs using 1
    module
  have hc := Fintype.linearIndependent_iff.mp huv _ hzero
  have h0 := hc 0
  have h1 := hc 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hsum : (3 : 𝕜) * w 2 = 0 := by linear_combination hw - h0 - h1
  have h2 := (mul_eq_zero.mp hsum).resolve_left (NeZero.ne _)
  intro j
  fin_cases j <;> simp_all

end LinearIndependent

namespace Affine.Triangle

variable {𝕜 V P : Type*} [DivisionRing 𝕜] [CharZero 𝕜] [AddCommGroup V]
  [Module 𝕜 V] [AffineSpace V P]

/-- The centroid of a triangle misses the affine line through any pair of vertices. -/
theorem centroid_ne_lineMap (s : Triangle 𝕜 P) (j k : Fin 3) (t : 𝕜) :
    s.centroid ≠ AffineMap.lineMap (s.points j) (s.points k) t := by
  have hp : ({j, k} : Set (Fin 3)) ≠ Set.univ := by
    intro he
    fin_cases j <;> fin_cases k <;> simp_all [Set.ext_iff, Fin.forall_fin_succ]
  have hc := s.centroid_notMem_affineSpan_of_ne_univ hp
  rw [Set.image_pair] at hc
  intro he
  apply hc
  rw [he]
  exact AffineMap.lineMap_mem _ (subset_affineSpan 𝕜 _ (by simp))
    (subset_affineSpan 𝕜 _ (by simp))

end Affine.Triangle
