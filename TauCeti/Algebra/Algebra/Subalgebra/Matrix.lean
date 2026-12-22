/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Matrix subalgebras

This file complements the `Subalgebra.matrix` API of `Mathlib.Algebra.Algebra.Subalgebra.Matrix`.

## Main results

* `Subalgebra.mem_matrix`: membership in the matrix subalgebra `S.matrix` is entrywise membership.
* `Subalgebra.mem_matrix_iff_fin_two`: membership for a `2 × 2` matrix in terms of its four entries.
* `Subalgebra.det_mem`: the determinant of a matrix with entries in `S` lies in `S`.
-/

public section

namespace Subalgebra

/-- A matrix lies in the matrix subalgebra `S.matrix` exactly when all its entries lie in `S`. -/
@[simp]
theorem mem_matrix {n R A : Type*} [Fintype n] [DecidableEq n] [CommSemiring R] [Semiring A]
    [Algebra R A] {S : Subalgebra R A} {M : Matrix n n A} : M ∈ S.matrix ↔ ∀ i j, M i j ∈ S :=
  .rfl

/-- A `2 × 2` matrix lies in `S.matrix` exactly when its four entries lie in `S`. -/
theorem mem_matrix_iff_fin_two {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {S : Subalgebra R A} {M : Matrix (Fin 2) (Fin 2) A} :
    M ∈ S.matrix ↔ M 0 0 ∈ S ∧ M 0 1 ∈ S ∧ M 1 0 ∈ S ∧ M 1 1 ∈ S := by
  simp only [mem_matrix, Fin.forall_fin_two, and_assoc]

/-- The determinant of a matrix with entries in a subalgebra lies in the subalgebra. -/
theorem det_mem {n R A : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing A]
    [Algebra R A] {S : Subalgebra R A} {M : Matrix n n A} (hM : M ∈ S.matrix) : M.det ∈ S := by
  rw [Matrix.det_apply]
  refine sum_mem fun σ _ ↦ ?_
  have h : ∏ i, M (σ i) i ∈ S := prod_mem fun i _ ↦ mem_matrix.1 hM _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ
  · rwa [hσ, one_smul]
  · rw [hσ, Units.neg_smul, one_smul]
    exact neg_mem h

end Subalgebra
