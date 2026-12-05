/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Traces across a coordinate cut

Compressing a pair of matrices by complementary coordinate projections isolates the entries
that cross the cut in opposite directions in the trace of their product.
-/

public section

open Finset

namespace Matrix

/-- The trace of a product crossing a coordinate cut in both directions. -/
theorem trace_diagonal_mul_mul_one_sub_diagonal_mul {ι R : Type*}
    [Fintype ι] [DecidableEq ι] [NonAssocRing R]
    (A B : Matrix ι ι R) (s : Finset ι) :
    let P := diagonal (fun i ↦ if i ∈ s then 1 else 0 : ι → R)
    (P * A * (1 - P) * B).trace =
      ∑ i ∈ s, ∑ j ∈ sᶜ, A i j * B j i := by
  dsimp only
  have hP : (1 : Matrix ι ι R) - diagonal (fun i ↦ if i ∈ s then 1 else 0) =
      diagonal (fun i ↦ if i ∈ s then 0 else 1) := by
    rw [← diagonal_one, diagonal_sub]
    congr 1
    funext i
    by_cases hi : i ∈ s <;> simp [hi]
  rw [hP]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply (M := _ * diagonal _), mul_diagonal,
    diagonal_mul]
  calc
    _ = ∑ i, if i ∈ s then ∑ j, if j ∈ sᶜ then A i j * B j i else 0 else 0 := by
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ s
      · simp only [hi, ite_true, one_mul]
        exact sum_congr rfl fun j _ ↦ by by_cases hj : j ∈ s <;> simp [hj]
      · simp [hi]
    _ = _ := by simp only [sum_ite_mem, univ_inter]

end Matrix
