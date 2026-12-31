/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Ring

/-!
# Multiplying a matrix over a module by scalar matrices on both sides

For a module `E` over a commutative semiring `R`, a matrix `x ∈ M_{m,n}(E)` can be multiplied on
the left by a scalar matrix `α ∈ M_{p,m}(R)` and on the right by a scalar matrix
`β ∈ M_{n,q}(R)`. Neither product is an instance of matrix multiplication, because the entries of
`x` and those of `α` and `β` have different types. This file defines the two-sided product
`Matrix.scalarMulMul α x β = α x β` and proves its algebraic properties.

## Main declarations

* `Matrix.scalarMulMul`: the matrix `α x β`, with entries `∑ k l, (α i k * β l j) • x k l`.
* `Matrix.scalarMulMul_add`, `Matrix.scalarMulMul_add_left`, `Matrix.scalarMulMul_add_right`,
  and the corresponding lemmas for `0` and `•`: the product is linear in each of its three
  arguments.
* `Matrix.scalarMulMul_scalarMulMul`: `α' (α x β) β' = (α' α) x (β β')`.
* `Matrix.submatrix_eq_scalarMulMul`, `Matrix.single_eq_scalarMulMul`: selecting rows and columns,
  and placing a single entry, are two-sided products.
* `Matrix.map_scalarMulMul`: linear maps applied entrywise commute with two-sided products.
* `Matrix.apply_scalarMulMul_eq_sum_single`: a linear map on matrices, evaluated at a two-sided
  product `α x β`, in terms of its values at the matrices with a single entry `x k l`.
* `Matrix.comp_scalarMulMul`: for a matrix `x` of matrices, flattening `α x β` gives the product
  of the flattened `x` with the Kronecker products `α ⊗ 1` and `β ⊗ 1`.
-/

public section

open scoped Kronecker

namespace Matrix

variable {l m n o p q R E F : Type*} [CommSemiring R] [AddCommMonoid E] [Module R E]
  [AddCommMonoid F] [Module R F]

section Fintype

variable [Fintype m] [Fintype n]

/-- The two-sided product `α x β` of a matrix `x` over a module by scalar matrices `α` and `β`,
with entries `∑ k l, (α i k * β l j) • x k l`. -/
def scalarMulMul (α : Matrix p m R) (x : Matrix m n E) (β : Matrix n q R) : Matrix p q E :=
  of fun i j ↦ ∑ k, ∑ l, (α i k * β l j) • x k l

@[simp]
theorem scalarMulMul_apply (α : Matrix p m R) (x : Matrix m n E) (β : Matrix n q R) (i : p)
    (j : q) : scalarMulMul α x β i j = ∑ k, ∑ l, (α i k * β l j) • x k l :=
  (rfl)

/-- Over the scalars themselves the two-sided product is matrix multiplication. -/
theorem scalarMulMul_eq_mul_mul (α : Matrix p m R) (x : Matrix m n R) (β : Matrix n q R) :
    scalarMulMul α x β = α * x * β := by
  ext i j
  simp only [scalarMulMul_apply, Matrix.mul_apply, Finset.sum_mul, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp]
theorem scalarMulMul_zero (α : Matrix p m R) (β : Matrix n q R) :
    scalarMulMul α (0 : Matrix m n E) β = 0 := by
  ext
  simp

theorem scalarMulMul_add (α : Matrix p m R) (x y : Matrix m n E) (β : Matrix n q R) :
    scalarMulMul α (x + y) β = scalarMulMul α x β + scalarMulMul α y β := by
  ext
  simp [Finset.sum_add_distrib]

@[simp]
theorem scalarMulMul_zero_left (x : Matrix m n E) (β : Matrix n q R) :
    scalarMulMul (0 : Matrix p m R) x β = 0 := by
  ext
  simp

@[simp]
theorem scalarMulMul_zero_right (α : Matrix p m R) (x : Matrix m n E) :
    scalarMulMul α x (0 : Matrix n q R) = 0 := by
  ext
  simp

theorem scalarMulMul_add_left (α α' : Matrix p m R) (x : Matrix m n E) (β : Matrix n q R) :
    scalarMulMul (α + α') x β = scalarMulMul α x β + scalarMulMul α' x β := by
  ext
  simp [add_mul, add_smul, Finset.sum_add_distrib]

theorem scalarMulMul_add_right (α : Matrix p m R) (x : Matrix m n E) (β β' : Matrix n q R) :
    scalarMulMul α x (β + β') = scalarMulMul α x β + scalarMulMul α x β' := by
  ext
  simp [mul_add, add_smul, Finset.sum_add_distrib]

/-- Two-sided products by scalar matrices are associative: `α' (α x β) β' = (α' α) x (β β')`. -/
theorem scalarMulMul_scalarMulMul [Fintype p] [Fintype q] (α' : Matrix l p R) (α : Matrix p m R)
    (x : Matrix m n E) (β : Matrix n q R) (β' : Matrix q o R) :
    scalarMulMul α' (scalarMulMul α x β) β' = scalarMulMul (α' * α) x (β * β') := by
  ext i j
  simp only [scalarMulMul_apply, Matrix.mul_apply, Finset.smul_sum, smul_smul, Finset.sum_mul_sum,
    Finset.sum_smul, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    ⟨fun a ↦ (a.2.2.1, a.2.2.2, a.1, a.2.1), fun a ↦ (a.2.2.1, a.2.2.2, a.1, a.2.1),
      fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ fun _ ↦ by
    dsimp only [Equiv.coe_fn_mk]
    congr 1
    ring

/-- Selecting rows and columns is a two-sided product by scalar matrices. -/
theorem submatrix_eq_scalarMulMul [DecidableEq m] [DecidableEq n] (x : Matrix m n E) (e : p → m)
    (f : q → n) :
    x.submatrix e f = scalarMulMul ((1 : Matrix m m R).submatrix e id) x
      ((1 : Matrix n n R).submatrix id f) := by
  ext i j
  simp [Matrix.one_apply, mul_ite, ite_smul]

omit [Fintype m] [Fintype n] in
/-- A matrix with the single entry `a` at `(i, j)` is the two-sided product of the `1 × 1` matrix
`[a]` by the standard basis column at `i` and the standard basis row at `j`. -/
theorem single_eq_scalarMulMul [DecidableEq m] [DecidableEq n] (i : m) (j : n) (a : E) :
    single i j a = scalarMulMul ((1 : Matrix m m R).submatrix id fun _ : Unit ↦ i)
      (of fun _ _ ↦ a) ((1 : Matrix n n R).submatrix (fun _ : Unit ↦ j) id) := by
  ext k r
  simp only [single_apply, scalarMulMul_apply, submatrix_apply, of_apply, id_eq,
    Matrix.one_apply, Finset.univ_unique, Finset.sum_singleton, eq_comm (a := k)]
  split_ifs <;> simp_all

@[simp]
theorem scalarMulMul_one_one [DecidableEq m] [DecidableEq n] (x : Matrix m n E) :
    scalarMulMul (1 : Matrix m m R) x (1 : Matrix n n R) = x := by
  simpa using (submatrix_eq_scalarMulMul (R := R) x id id).symm

/-- A scalar on the left factor of a two-sided product multiplies the product. -/
@[simp]
theorem scalarMulMul_smul_left (c : R) (α : Matrix p m R) (x : Matrix m n E)
    (β : Matrix n q R) : scalarMulMul (c • α) x β = c • scalarMulMul α x β := by
  ext i j
  simp only [scalarMulMul_apply, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul,
    mul_assoc]

/-- A scalar on the middle factor of a two-sided product multiplies the product. The scalars may
be any that commute with those of the outer factors. -/
@[simp]
theorem scalarMulMul_smul {S : Type*} [DistribSMul S E] [SMulCommClass S R E] (c : S)
    (α : Matrix p m R) (x : Matrix m n E) (β : Matrix n q R) :
    scalarMulMul α (c • x) β = c • scalarMulMul α x β := by
  ext
  simp only [scalarMulMul_apply, Matrix.smul_apply, Finset.smul_sum, smul_comm c]

/-- A scalar on the right factor of a two-sided product multiplies the product. -/
@[simp]
theorem scalarMulMul_smul_right (c : R) (α : Matrix p m R) (x : Matrix m n E)
    (β : Matrix n q R) : scalarMulMul α x (c • β) = c • scalarMulMul α x β := by
  ext
  simp only [scalarMulMul_apply, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul,
    mul_left_comm]

/-- Reindexing a two-sided product by scalar matrices. -/
theorem scalarMulMul_submatrix {m' n' p' q' : Type*} [Fintype m'] [Fintype n']
    (α : Matrix p m R) (x : Matrix m n E) (β : Matrix n q R) (e : p' → p) (f : q' → q)
    (g : m' ≃ m) (h : n' ≃ n) :
    scalarMulMul (α.submatrix e g) (x.submatrix g h) (β.submatrix h f) =
      (scalarMulMul α x β).submatrix e f := by
  ext i j
  simp only [scalarMulMul_apply, submatrix_apply]
  exact Fintype.sum_equiv g _ _ fun k ↦ Fintype.sum_equiv h _ _ fun l ↦ rfl

/-- A linear map applied entrywise commutes with two-sided products by scalar matrices. -/
@[simp]
theorem map_scalarMulMul (u : E →ₗ[R] F) (α : Matrix p m R) (x : Matrix m n E)
    (β : Matrix n q R) : (scalarMulMul α x β).map u = scalarMulMul α (x.map u) β := by
  ext i j
  simp [map_sum]

/-- The value at `α x β` of a linear map `T` on matrices is the combination, with coefficients
`α i k * β l j`, of its values at the matrices with the single entry `x k l` at `(i, j)`. -/
theorem apply_scalarMulMul_eq_sum_single [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (T : Matrix p q E →ₗ[R] F) (α : Matrix p m R) (x : Matrix m n E) (β : Matrix n q R) :
    T (scalarMulMul α x β) = ∑ i : p × m, ∑ j : q × n,
      (α i.1 i.2 * β j.2 j.1) • T (single i.1 j.1 (x i.2 j.2)) := by
  rw [matrix_eq_sum_single (scalarMulMul α x β)]
  simp only [scalarMulMul_apply, ← singleLinearMap_apply (R := R), map_sum, map_smul,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Flattening a two-sided product of a matrix of matrices: the scalar matrices act on the outer
indices, so they become the Kronecker products `α ⊗ 1` and `β ⊗ 1`. -/
theorem comp_scalarMulMul {k k' : Type*} [Fintype k] [Fintype k'] [DecidableEq k]
    [DecidableEq k'] (α : Matrix p m R) (x : Matrix m n (Matrix k k' E)) (β : Matrix n q R) :
    comp p q k k' E (scalarMulMul α x β) =
      scalarMulMul (α ⊗ₖ (1 : Matrix k k R)) (comp m n k k' E x)
        (β ⊗ₖ (1 : Matrix k' k' R)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [Matrix.sum_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_smul, mul_ite]

end Fintype

end Matrix
