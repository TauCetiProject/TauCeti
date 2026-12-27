/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Valuation.Integers

/-!
# Matrices over the integers of a valuation

Let `v` be a valuation on a ring `R`. A matrix with entries in the integers `v.integer` does not
increase the largest valuation of a vector: if every coordinate of `z` has valuation below `D`,
so does every coordinate of `A *ᵥ z` (`Valuation.map_mulVec_lt`). An invertible such matrix
therefore preserves this bound in both directions
(`Valuation.map_lt_of_forall_map_mulVec_lt`). The non-strict bound `Valuation.map_mulVec_le` is for
vectors with coordinates in `R`.
-/

public section

open Matrix

namespace Valuation

variable {R Γ₀ m ι : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ₀] [Fintype ι]

/-- A matrix over the integers of `v` does not increase the largest valuation of a vector:
if `v (z t) < D` for every `t`, then `v ((A *ᵥ z) s) < D` for every `s`. The matrix may be
rectangular; its column index must be nonempty, since otherwise `A *ᵥ z = 0` and `D` may be `0`. -/
theorem map_mulVec_lt [Nonempty ι] (v : Valuation R Γ₀) (A : Matrix m ι v.integer)
    {z : ι → v.integer} {D : Γ₀} (hz : ∀ t, v (z t : R) < D) (s : m) : v ((A *ᵥ z) s : R) < D := by
  rw [mulVec_apply_eq_sum]
  push_cast
  refine v.map_sum_lt (zero_le.trans_lt (hz (Classical.arbitrary ι))).ne' fun t _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left' (A s t).property).trans_lt (hz t)

/-- A matrix over the integers of `v` does not raise a bound of the valuations of the coordinates of
a vector: if `v (y t) ≤ D` for every `t`, then `v ((A *ᵥ y) s) ≤ D` for every `s`. In contrast to
`Valuation.map_mulVec_lt`, the coordinates of `y` are in the ambient ring `R`, and the column index
can be empty. -/
theorem map_mulVec_le (v : Valuation R Γ₀) (A : Matrix m ι v.integer) {y : ι → R} {D : Γ₀}
    (hy : ∀ t, v (y t) ≤ D) (s : m) : v ((A.map v.integer.subtype *ᵥ y) s) ≤ D := by
  rw [mulVec_apply_eq_sum]
  refine v.map_sum_le fun t _ ↦ ?_
  rw [Matrix.map_apply, Subring.subtype_apply, map_mul]
  exact (mul_le_of_le_one_left' (A s t).property).trans (hy t)

/-- An invertible matrix over the integers of `v` preserves the largest valuation of a vector:
if `v ((A *ᵥ z) t) < D` for every `t`, then `v (z s) < D` for every `s`. -/
theorem map_lt_of_forall_map_mulVec_lt [DecidableEq ι] (v : Valuation R Γ₀)
    {A : Matrix ι ι v.integer} (hA : IsUnit A) {z : ι → v.integer} {D : Γ₀}
    (hz : ∀ t, v ((A *ᵥ z) t : R) < D) (s : ι) : v (z s : R) < D := by
  have : Nonempty ι := ⟨s⟩
  obtain ⟨u, rfl⟩ := hA
  rw [← one_mulVec z, ← u.inv_mul, ← mulVec_mulVec]
  exact v.map_mulVec_lt _ hz s

end Valuation
