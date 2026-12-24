/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.Margin

/-!
# Examples of the homogeneous hard-margin problem

The homogeneous problem minimizes `‖w‖` subject to `1 ≤ y i * ⟪w, x i⟫`; by
`TauCeti.mk_zero_mem_hardFeasible_iff_one_le_margin` these are the directions of margin at least
`1` on the points `a i = y i • x i`.

* For the points `a = ((1, 0), (0, 1))` of the Euclidean plane, the unique solution is `(1, 1)`.
  The nearest point of the hull to the origin is `c = (1/2, 1/2)`, and `(‖c‖ ^ 2)⁻¹ • c = (1, 1)`.
* A point `a i = 0` makes the problem infeasible, and the hull then contains the origin.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace TauCeti.Examples.HomogeneousHardMargin

/-- For the points `(1, 0)` and `(0, 1)`, the shortest direction of margin at least `1` is
`(1, 1)`, obtained from the nearest point `c = (1/2, 1/2)` of their hull to the origin. -/
example (w : EuclideanSpace ℝ (Fin 2)) :
    let a : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0], !₂[0, 1]]
    (1 ≤ margin a w ∧ IsMinOn (‖·‖) {v | 1 ≤ margin a v} w) ↔ w = !₂[1, 1] := by
  intro a
  set c : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1 / 2]
  have hc : c ∈ convexHull ℝ (range a) := by
    have h := convex_convexHull ℝ (range a) (subset_convexHull ℝ _ (mem_range_self 0))
      (subset_convexHull ℝ _ (mem_range_self 1)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    convert h using 1
    ext i
    fin_cases i <;> simp [a, c]
  have hsol : (‖c‖ ^ 2)⁻¹ • c = !₂[1, 1] := by
    rw [EuclideanSpace.real_norm_sq_eq]
    ext i
    fin_cases i <;> norm_num [c, Fin.sum_univ_two]
  rw [← hsol]
  refine isMinOn_norm_setOf_one_le_margin_iff a hc ?_
  rw [hsol]
  simp [a, Fin.forall_fin_two, PiLp.inner_apply, Fin.sum_univ_two]

/-- A point at the origin makes the homogeneous problem infeasible, and the hull of the points then
lies at distance `0` from the origin. -/
example {ι E : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ι → E) {i : ι} (hi : a i = 0) :
    (¬∃ w, 1 ≤ margin a w) ∧ infDist 0 (convexHull ℝ (range a)) = 0 := by
  have hd := infDist_zero_of_mem (hi ▸ subset_convexHull ℝ (range a) (mem_range_self i))
  refine ⟨?_, hd⟩
  rw [exists_one_le_margin_iff a, hd]
  simp

end TauCeti.Examples.HomogeneousHardMargin
