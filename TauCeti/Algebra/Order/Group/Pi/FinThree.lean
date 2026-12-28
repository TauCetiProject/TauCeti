/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Directions in the plane `u + v + w = 0`

Two points `u`, `w` of the plane `{x : Fin 3 → R | ∑ j, x j = 0}` that share their `(i + 1)`-th
coordinate differ by a multiple of `e_i - e_{i+2}`, namely by `w i - u i`
(`Pi.eq_add_single_sub_single_of_sum_eq_zero`). Over an ordered additive group, `w` therefore lies
on the ray from `u` in the direction `e_i - e_{i+2}` exactly when `u` and `w` share their
`(i + 1)`-th coordinate and `u i ≤ w i` (`Pi.exists_eq_add_single_sub_single_iff`). These are the
two descriptions of the edges of a honeycomb.

## Main results

* `Pi.eq_add_single_sub_single_of_sum_eq_zero`, `Pi.exists_eq_add_single_sub_single_iff`.
-/

public section

namespace Pi

variable {R : Type*} [AddCommGroup R]

/-- Two points `u`, `w` of the plane `u + v + w = 0` sharing their `(i + 1)`-th coordinate differ by
`w i - u i` times `e_i - e_{i+2}`. -/
theorem eq_add_single_sub_single_of_sum_eq_zero {u w : Fin 3 → R} (hu : ∑ j, u j = 0)
    (hw : ∑ j, w j = 0) {i : Fin 3} (hi : u (i + 1) = w (i + 1)) :
    w = u + Pi.single i (w i - u i) - Pi.single (i + 2) (w i - u i) := by
  have hrot (v : Fin 3 → R) : ∑ j, v j = v i + v (i + 1) + v (i + 2) := by
    fin_cases i <;> simp [Fin.sum_univ_three] <;> abel
  have h01 : i + 1 ≠ i := by fin_cases i <;> decide
  have h02 : i + 2 ≠ i := by fin_cases i <;> decide
  have h12 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  rw [hrot] at hu hw
  have key : w (i + 2) = u (i + 2) - (w i - u i) := by
    rw [eq_neg_of_add_eq_zero_right hw, eq_neg_of_add_eq_zero_right hu, hi]; abel
  funext j
  obtain rfl | rfl | rfl : j = i ∨ j = i + 1 ∨ j = i + 2 := by
    fin_cases i <;> fin_cases j <;> decide
  · simp [h02.symm]
  · simp [h01, h12, hi]
  · simp [h02, key]

/-- **Edge-constant and directional descriptions agree**: for two points `u`, `w` of the plane
`u + v + w = 0`, the point `w` lies on the ray from `u` in the direction `e_i - e_{i+2}` if and
only if `u` and `w` share their `(i + 1)`-th coordinate and `u i ≤ w i`. -/
theorem exists_eq_add_single_sub_single_iff [Preorder R] [IsOrderedAddMonoid R] {u w : Fin 3 → R}
    (hu : ∑ j, u j = 0) (hw : ∑ j, w j = 0) (i : Fin 3) :
    (∃ ℓ, 0 ≤ ℓ ∧ w = u + Pi.single i ℓ - Pi.single (i + 2) ℓ) ↔
      u (i + 1) = w (i + 1) ∧ u i ≤ w i := by
  have h01 : i + 1 ≠ i := by fin_cases i <;> decide
  have h02 : i + 2 ≠ i := by fin_cases i <;> decide
  have h12 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  constructor
  · rintro ⟨ℓ, hℓ, rfl⟩
    simp [h01, h12, h02.symm, hℓ]
  · rintro ⟨hi, hle⟩
    exact ⟨w i - u i, sub_nonneg.mpr hle, eq_add_single_sub_single_of_sum_eq_zero hu hw hi⟩

end Pi
