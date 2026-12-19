/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.LinearAlgebra.Eigenspace.Triangularization
import TauCeti.LinearAlgebra.Matrix.Kronecker.Charpoly

/-!
# The characteristic polynomial of a Kronecker sum

The Kronecker sum of square matrices `A` and `B` is `A ⊗ₖ 1 + 1 ⊗ₖ B`; it is the matrix of
`f ⊗ id + id ⊗ g` when `A` and `B` are the matrices of `f` and `g`, and the adjacency matrix of a
box (Cartesian) product of graphs is the Kronecker sum of the adjacency matrices of the factors.

If `A` and `B` are upper triangular, so is their Kronecker sum for the lexicographic order on
pairs of indices, with diagonal the sums `A i i + B j j`. Over a field where the characteristic
polynomials of `A` and `B` split, Schur triangularization
(`LinearMap.exists_basis_toMatrix_isUpperTriangular`) reduces to this case: the characteristic
polynomial of the Kronecker sum is `∏ (X - (α + β))`, the product running over all pairs of a
root `α` of that of `A` and a root `β` of that of `B`, counted with multiplicity. This is the
additive counterpart of `Matrix.charpoly_kronecker_of_splits`, and the proof follows it.

## Main results

* `Matrix.IsUpperTriangular.kronecker_one_add_one_kronecker`: the Kronecker sum of two upper
  triangular matrices is upper triangular for the lexicographic order.
* `Matrix.charpoly_kronecker_one_add_one_kronecker_of_isUpperTriangular`: its characteristic
  polynomial is the product of the `X - (A i i + B j j)`.
* `Matrix.charpoly_kronecker_one_add_one_kronecker_of_splits`: if the characteristic polynomials
  of `A` and `B` split, that of `A ⊗ₖ 1 + 1 ⊗ₖ B` is the product of the `X - (α + β)` over pairs
  of roots.

## References

* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press (1991),
  Theorem 4.4.5.
-/

public section

open Polynomial
open scoped Kronecker

namespace Matrix

/-- The Kronecker sum `A ⊗ₖ 1 + 1 ⊗ₖ B` of two upper triangular matrices is upper triangular for
the lexicographic order on pairs of indices. -/
theorem IsUpperTriangular.kronecker_one_add_one_kronecker {α m n : Type*} [NonAssocSemiring α]
    [Preorder m] [Preorder n] [DecidableEq m] [DecidableEq n] {A : Matrix m m α}
    {B : Matrix n n α} (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) :
    (reindex toLex toLex
      (A ⊗ₖ (1 : Matrix n n α) + (1 : Matrix m m α) ⊗ₖ B)).IsUpperTriangular := by
  have h := (IsUpperTriangular.kronecker hA
      (blockTriangular_one (b := id) : (1 : Matrix n n α).IsUpperTriangular)).add
    (IsUpperTriangular.kronecker
      (blockTriangular_one (b := id) : (1 : Matrix m m α).IsUpperTriangular) hB)
  intro i j hij
  simpa [reindex_apply, submatrix_apply] using h hij

variable {R : Type*} [CommRing R] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
  [DecidableEq n]

/-- The characteristic polynomial of the Kronecker sum `A ⊗ₖ 1 + 1 ⊗ₖ B` of two upper triangular
matrices is the product of the `X - C (A i i + B j j)` over its diagonal entries. -/
theorem charpoly_kronecker_one_add_one_kronecker_of_isUpperTriangular [LinearOrder m]
    [LinearOrder n] {A : Matrix m m R} {B : Matrix n n R} (hA : A.IsUpperTriangular)
    (hB : B.IsUpperTriangular) :
    (A ⊗ₖ (1 : Matrix n n R) + (1 : Matrix m m R) ⊗ₖ B).charpoly =
      ∏ i, ∏ j, (X - C (A i i + B j j)) := by
  rw [← charpoly_reindex toLex,
    charpoly_of_isUpperTriangular _ (hA.kronecker_one_add_one_kronecker hB),
    ← Fintype.prod_prod_type']
  refine Fintype.prod_equiv toLex.symm _ _ fun x ↦ ?_
  simp [Matrix.add_apply]

/-- **The characteristic polynomial of a Kronecker sum.** Over a field where the characteristic
polynomials of `A` and `B` split, the characteristic polynomial of `A ⊗ₖ 1 + 1 ⊗ₖ B` is the
product of the `X - C (α + β)` over all pairs of a root `α` of that of `A` and a root `β` of that
of `B`, counted with multiplicity. -/
theorem charpoly_kronecker_one_add_one_kronecker_of_splits {K : Type*} [Field K]
    {A : Matrix m m K} {B : Matrix n n K} (hA : A.charpoly.Splits) (hB : B.charpoly.Splits) :
    (A ⊗ₖ (1 : Matrix n n K) + (1 : Matrix m m K) ⊗ₖ B).charpoly =
      (((A.charpoly.roots ×ˢ B.charpoly.roots).map fun x ↦ x.1 + x.2).map (X - C ·)).prod := by
  let b := Pi.basisFun K m
  let e := Pi.basisFun K n
  rw [← charpoly_toLin _ (b.tensorProduct e), map_add, toLin_kronecker, toLin_kronecker,
    toLin_one, toLin_one]
  rw [← charpoly_toLin A b] at hA ⊢
  rw [← charpoly_toLin B e] at hB ⊢
  -- Schur triangularization of `A` and `B` makes their Kronecker sum upper triangular.
  obtain ⟨b', hbtri, hα⟩ := (toLin b b A).exists_basis_toMatrix_isUpperTriangular hA
  obtain ⟨e', hetri, hβ⟩ := (toLin e e B).exists_basis_toMatrix_isUpperTriangular hB
  rw [← LinearMap.charpoly_toMatrix _ (b'.tensorProduct e'), map_add, TensorProduct.toMatrix_map,
    TensorProduct.toMatrix_map, LinearMap.toMatrix_id, LinearMap.toMatrix_id,
    charpoly_kronecker_one_add_one_kronecker_of_isUpperTriangular hbtri hetri, ← hα, ← hβ]
  simp only [Multiset.map_map, Function.comp_def, Multiset.prod_map_product_eq_prod_prod,
    Finset.prod_eq_multiset_prod]

end Matrix
