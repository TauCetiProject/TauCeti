/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Valuation.Basic

/-!
# Valuations of the coordinates of a matrix-vector product

Let `v` be a valuation on a ring `R`. If the entries of a row of a matrix `A` have valuation at
most `C` and the coordinates of `y` have valuation at most `D`, then the corresponding coordinate of
`A *ᵥ y` has valuation at most `C * D` (`Valuation.map_mulVec_le`). In particular a matrix with
entries in the integers of `v` does not increase the largest valuation of a vector. The strict form
of this statement is `Valuation.map_mulVec_lt`.
-/

public section

open Matrix

namespace Valuation

variable {R Γ₀ m ι : Type*} [Ring R] [LinearOrderedCommMonoidWithZero Γ₀] [Fintype ι]

/-- If the entries of row `s` of a matrix `A` have valuation at most `C` and the coordinates of `y`
have valuation at most `D`, then coordinate `s` of `A *ᵥ y` has valuation at most `C * D`. -/
theorem map_mulVec_le (v : Valuation R Γ₀) {A : Matrix m ι R} {y : ι → R} {C D : Γ₀} {s : m}
    (hA : ∀ t, v (A s t) ≤ C) (hy : ∀ t, v (y t) ≤ D) : v ((A *ᵥ y) s) ≤ C * D := by
  rw [mulVec_apply_eq_sum]
  refine v.map_sum_le fun t _ ↦ ?_
  rw [map_mul]
  exact mul_le_mul' (hA t) (hy t)

/-- If the entries of row `s` of a matrix `A` have valuation at most `1` and the coordinates of `y`
have valuation less than `D`, then so does coordinate `s` of `A *ᵥ y`. The bound `D` must be
nonzero, since the column index can be empty, and then `A *ᵥ y = 0`. -/
theorem map_mulVec_lt (v : Valuation R Γ₀) {A : Matrix m ι R} {y : ι → R} {D : Γ₀} {s : m}
    (hA : ∀ t, v (A s t) ≤ 1) (hD : D ≠ 0) (hy : ∀ t, v (y t) < D) : v ((A *ᵥ y) s) < D := by
  rw [mulVec_apply_eq_sum]
  refine v.map_sum_lt hD fun t _ ↦ ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left' (hA t)).trans_lt (hy t)

end Valuation
