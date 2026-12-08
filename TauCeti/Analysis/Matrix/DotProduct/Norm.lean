/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The sup norm and the dot product

For a real vector `w : n → ℝ` over a finite index type, each coordinate satisfies
`w i ^ 2 ≤ w ⬝ᵥ w`, so the sup norm is at most the Euclidean length: a bound `w ⬝ᵥ w ≤ B ^ 2`
with `0 ≤ B` gives `‖w‖ ≤ B` (`Matrix.norm_le_of_dotProduct_self_le_sq`).
-/

public section

namespace Matrix

variable {n : Type*} [Fintype n]

/-- A real vector whose Euclidean length is at most `B` has sup norm at most `B`:
`w ⬝ᵥ w ≤ B ^ 2` and `0 ≤ B` give `‖w‖ ≤ B`. -/
theorem norm_le_of_dotProduct_self_le_sq {w : n → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hw : w ⬝ᵥ w ≤ B ^ 2) : ‖w‖ ≤ B := by
  refine (pi_norm_le_iff_of_nonneg hB).2 fun i ↦ ?_
  rw [Real.norm_eq_abs, ← pow_le_pow_iff_left₀ (abs_nonneg _) hB two_ne_zero, sq_abs, sq]
  exact (Finset.single_le_sum (f := fun j ↦ w j * w j) (fun j _ ↦ mul_self_nonneg _)
    (Finset.mem_univ i)).trans hw

end Matrix
