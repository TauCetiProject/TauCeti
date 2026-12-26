/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.LinearAlgebra.Matrix.Module

/-!
# Linear systems with unknowns in a module

A linear system with an invertible matrix can be solved in every module: if the right-hand sides
lie in a submodule, so do the unknowns.

## Main results

* `Matrix.nonsing_inv_sum_smul`: inverse-matrix cancellation on a family in a module.
* `Matrix.mem_of_forall_sum_smul_mem`: the unknowns of a linear system with invertible matrix lie in
  every submodule that contains the right-hand sides.
-/

public section

namespace Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] {A : Matrix n n R}

/-- Applying an invertible square matrix and then its nonsingular inverse to a family in
an `R`-module recovers every entry. -/
theorem nonsing_inv_sum_smul {M : Type*} [AddCommMonoid M] [Module R M]
    (hA : IsUnit A.det) (v : n → M) (i : n) :
    ∑ j, A⁻¹ i j • ∑ l, A j l • v l = v i := by
  rw [← sum_mul_apply_smul, nonsing_inv_mul A hA]
  simp [Matrix.one_apply, ite_smul]

/-- If a square matrix is invertible, then a vector with entries in a module has its entries in a
submodule as soon as the image of the vector under the matrix does. -/
theorem mem_of_forall_sum_smul_mem {M : Type*} [AddCommMonoid M] [Module R M] {N : Submodule R M}
    (hA : IsUnit A.det) {y : n → M} (h : ∀ i, ∑ j, A i j • y j ∈ N) (i : n) : y i ∈ N := by
  rw [← nonsing_inv_sum_smul hA y i]
  exact sum_mem fun j _ => N.smul_mem _ (h j)

end Matrix
