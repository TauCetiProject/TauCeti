/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

/-!
# The finite Schur test

`Finset.two_mul_abs_sum_sum_mul_mul_le` bounds a finite bilinear sum `∑ i, ∑ j, B i j * u i * v j`
by the sums of squares of `u` and `v`, when the absolute row sums of `B` are at most `a` and its
absolute column sums are at most `b`: twice its absolute value is at most
`a * ∑ i, u i ^ 2 + b * ∑ j, v j ^ 2`. For `u = v` and `a = b` this bounds the quadratic form of
a square array by `a * ∑ i, u i ^ 2`.
-/

public section

namespace Finset

/-- **The finite Schur test.** If the absolute row sums of `B` on `s ×ˢ t` are at most `a` and its
absolute column sums are at most `b`, then
`2 * |∑ i ∈ s, ∑ j ∈ t, B i j * u i * v j| ≤ a * ∑ i ∈ s, u i ^ 2 + b * ∑ j ∈ t, v j ^ 2`. -/
theorem two_mul_abs_sum_sum_mul_mul_le {ι κ R : Type*} [CommRing R] [LinearOrder R]
    [IsOrderedRing R] {s : Finset ι} {t : Finset κ} {B : ι → κ → R} {a b : R}
    (ha : ∀ i ∈ s, ∑ j ∈ t, |B i j| ≤ a) (hb : ∀ j ∈ t, ∑ i ∈ s, |B i j| ≤ b)
    (u : ι → R) (v : κ → R) :
    2 * |∑ i ∈ s, ∑ j ∈ t, B i j * u i * v j| ≤ a * ∑ i ∈ s, u i ^ 2 + b * ∑ j ∈ t, v j ^ 2 := by
  have hterm (i : ι) (j : κ) :
      2 * |B i j * u i * v j| ≤ |B i j| * u i ^ 2 + |B i j| * v j ^ 2 := by
    have h := mul_nonneg (abs_nonneg (B i j)) (sq_nonneg (|u i| - |v j|))
    rw [abs_mul, abs_mul, ← sq_abs (u i), ← sq_abs (v j)]
    linear_combination h
  calc 2 * |∑ i ∈ s, ∑ j ∈ t, B i j * u i * v j|
      ≤ 2 * ∑ i ∈ s, ∑ j ∈ t, |B i j * u i * v j| := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le_two
        exact (abs_sum_le_sum_abs (fun i ↦ ∑ j ∈ t, B i j * u i * v j) s).trans
          (sum_le_sum fun i _ ↦ abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i ∈ s, ∑ j ∈ t, (|B i j| * u i ^ 2 + |B i j| * v j ^ 2) := by
        simp only [mul_sum]
        exact sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ hterm i j
    _ = ∑ i ∈ s, (∑ j ∈ t, |B i j|) * u i ^ 2 + ∑ j ∈ t, (∑ i ∈ s, |B i j|) * v j ^ 2 := by
        simp only [sum_add_distrib, sum_mul]
        rw [sum_comm (s := t)]
    _ ≤ _ := by
        rw [mul_sum, mul_sum]
        exact add_le_add
          (sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right (ha i hi) (sq_nonneg _))
          (sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (hb j hj) (sq_nonneg _))

end Finset
