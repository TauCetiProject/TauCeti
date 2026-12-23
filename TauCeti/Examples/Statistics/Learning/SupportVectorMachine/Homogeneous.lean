/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Statistics.Learning.SupportVectorMachine.HardMargin

/-!
# Examples of the homogeneous hard-margin problem

The homogeneous problem minimizes `‖w‖` subject to `1 ≤ y i * ⟪w, x i⟫`; by
`TauCeti.mk_zero_mem_hardFeasible_iff_one_le_margin` these are the directions of margin at least
`1` on the points `a i = y i • x i`.

* For the points `a = ((1, 0), (0, 1))` of the Euclidean plane, the unique solution is `(1, 1)`.
  The nearest point of the hull to the origin is `c = (1/2, 1/2)`, and `(‖c‖ ^ 2)⁻¹ • c = (1, 1)`.
* A point `a i = 0` makes the problem infeasible, and the hull then contains the origin.
-/

public section

open Set Metric
open scoped RealInnerProductSpace

namespace TauCeti.Examples.HomogeneousHardMargin

/-- The two unit vectors of the Euclidean plane. -/
noncomputable abbrev a : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0], !₂[0, 1]]

/-- The midpoint `(1/2, 1/2)` of the two points, the nearest point of their hull to the origin. -/
noncomputable abbrev c : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1 / 2]

/-- The midpoint `c` lies in the convex hull of the two points. -/
theorem c_mem_convexHull : c ∈ convexHull ℝ (range a) := by
  have h := convex_convexHull ℝ (range a) (subset_convexHull ℝ _ (mem_range_self 0))
    (subset_convexHull ℝ _ (mem_range_self 1)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  convert h using 1
  ext i
  fin_cases i <;> simp

/-- The squared norm of `c` is `1 / 2`. -/
theorem norm_c_sq : ‖c‖ ^ 2 = 1 / 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  norm_num [Fin.sum_univ_two]

/-- A direction has margin at least `1` on the two unit vectors exactly when both of its
coordinates are at least `1`. -/
theorem one_le_margin_iff {w : EuclideanSpace ℝ (Fin 2)} :
    1 ≤ margin a w ↔ 1 ≤ w 0 ∧ 1 ≤ w 1 := by
  simp [Fin.forall_fin_two, PiLp.inner_apply, Fin.sum_univ_two]

/-- For the points `(1, 0)` and `(0, 1)`, the shortest direction of margin at least `1` is
`(1, 1)`. -/
example (w : EuclideanSpace ℝ (Fin 2)) :
    (1 ≤ margin a w ∧ IsMinOn (‖·‖) {v | 1 ≤ margin a v} w) ↔ w = !₂[1, 1] := by
  have hc0 : 0 < ‖c‖ := by nlinarith [norm_c_sq, norm_nonneg c]
  have hsol : (‖c‖ ^ 2)⁻¹ • c = !₂[1, 1] := by
    rw [norm_c_sq]
    ext i
    fin_cases i <;> norm_num
  have hnorm : ‖(!₂[1, 1] : EuclideanSpace ℝ (Fin 2))‖ = ‖c‖⁻¹ := by
    rw [← hsol, norm_smul, norm_inv, norm_pow, norm_norm, norm_c_sq]
    field_simp
    nlinarith [norm_c_sq]
  have hone : 1 ≤ margin a !₂[1, 1] := one_le_margin_iff.2 (by simp)
  constructor
  · rintro ⟨hw, hmin⟩
    rw [← hsol]
    exact eq_inv_norm_sq_smul_of_one_le_margin a c_mem_convexHull hw
      (hnorm ▸ isMinOn_iff.1 hmin _ hone)
  · rintro rfl
    refine ⟨hone, isMinOn_iff.2 fun v hv => ?_⟩
    have := one_le_norm_mul_norm_of_one_le_margin hv c_mem_convexHull
    rw [hnorm, inv_le_iff_one_le_mul₀' hc0]
    exact this

/-- A point at the origin makes the homogeneous problem infeasible, and the hull of the points then
lies at distance `0` from the origin. -/
example {ι E : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ι → E) {i : ι} (hi : a i = 0) :
    (¬∃ w, 1 ≤ margin a w) ∧ infDist 0 (convexHull ℝ (range a)) = 0 := by
  refine ⟨fun ⟨w, hw⟩ => ?_, infDist_zero_of_mem (hi ▸ subset_convexHull ℝ _ (mem_range_self i))⟩
  have := hw.trans (margin_le_inner a w i)
  rw [hi, inner_zero_right] at this
  exact absurd this (by norm_num)

end TauCeti.Examples.HomogeneousHardMargin
