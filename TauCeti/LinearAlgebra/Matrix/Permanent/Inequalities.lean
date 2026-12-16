/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.AbsoluteValue.Int
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Permanent

/-!
# Permanent inequalities and identities

The permanent sums products that select one entry from each row and column.
This file bounds the permanent by column sums and computes it for scaled and triangular matrices.

## Main results

* `Matrix.abs_det_le_permanent`: The entrywise absolute values give a determinant bound.
* `Matrix.permanent_le_prod_colSum`: The product of column sums bounds a nonnegative permanent.
* `Matrix.permanent_diagonal_mul_mul_diagonal`: Diagonal scaling factors out of the permanent.
* `Matrix.permanent_of_blockTriangular_id`: An upper triangular permanent is the diagonal product.

## References

* S. Treil, Chapter 3, formula (4.2), for the Leibniz expansion of the determinant.
-/

public section

open scoped BigOperators
open Finset

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n]

/-- The permanent of the entrywise absolute values bounds the absolute value of the determinant. -/
theorem abs_det_le_permanent [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (V : Matrix n n R) : |V.det| ≤ (V.map abs).permanent := by
  rw [det_apply, permanent]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  change (AbsoluteValue.abs : AbsoluteValue R R)
    (Equiv.Perm.sign σ • (∏ i, V (σ i) i)) = ∏ i, |V (σ i) i|
  rw [AbsoluteValue.map_units_int_smul]
  exact Finset.abs_prod univ (fun i => V (σ i) i)

/-- The permanent of a nonnegative matrix is at most the product of its column sums. -/
theorem permanent_le_prod_colSum [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    (V : Matrix n n R) (hV : ∀ i j, 0 ≤ V i j) :
    V.permanent ≤ ∏ j, ∑ i, V i j := by
  rw [permanent, Fintype.prod_sum (fun j i : n => V i j)]
  let f : Equiv.Perm n → n → n := fun σ => σ
  have hf : Set.InjOn f (↑(univ : Finset (Equiv.Perm n)) : Set (Equiv.Perm n)) :=
    fun _ _ _ _ h => Equiv.coe_fn_injective h
  calc
    (∑ σ : Equiv.Perm n, ∏ j, V (σ j) j) =
        ∑ g ∈ univ.image f, ∏ j, V (g j) j := by
          rw [Finset.sum_image hf]
    _ ≤ ∑ g : n → n, ∏ j, V (g j) j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun g _ _ => Finset.prod_nonneg (fun j _ => hV (g j) j))

/-- Scaling rows and columns scales the permanent by the product of all scaling factors. -/
theorem permanent_diagonal_mul_mul_diagonal [CommSemiring R]
    (V : Matrix n n R) (a b : n → R) :
    (diagonal a * V * diagonal b).permanent =
      (∏ i, a i) * (∏ i, b i) * V.permanent := by
  simp only [permanent, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  simp only [mul_diagonal, diagonal_mul, Finset.prod_mul_distrib]
  rw [Equiv.prod_comp σ a]
  exact mul_right_comm _ _ _

/-- The permanent of an upper triangular matrix is the product of its diagonal entries. -/
theorem permanent_of_blockTriangular_id [LinearOrder n] [CommSemiring R]
    (V : Matrix n n R) (hV : V.BlockTriangular id) :
    V.permanent = ∏ i, V i i := by
  rw [permanent]
  calc
    (∑ σ : Equiv.Perm n, ∏ i, V (σ i) i) = ∏ i, V ((1 : Equiv.Perm n) i) i := by
      refine Finset.sum_eq_single_of_mem 1 (mem_univ _) (fun σ _ hσ => ?_)
      suffices h : ∃ i, i < σ i by
        obtain ⟨i, hi⟩ := h
        exact Finset.prod_eq_zero (mem_univ i) (hV hi)
      by_contra h
      have hle (j : n) : σ j ≤ j := not_lt.mp (fun hj => h ⟨j, hj⟩)
      apply hσ
      apply Equiv.ext
      intro i
      rw [Equiv.Perm.one_apply]
      apply le_antisymm (hle i)
      by_contra hi
      let f (j : n) : ℕ := if i ≤ j then 1 else 0
      have hpoint (j : n) (_ : j ∈ (univ : Finset n)) : f (σ j) ≤ f j := by
        by_cases hj : i ≤ σ j
        · have hj' : i ≤ j := le_trans hj (hle j)
          simp [f, hj, hj']
        · simp [f, hj]
      have hsame := (Finset.sum_eq_sum_iff_of_le hpoint).mp (Equiv.sum_comp σ f)
      simpa [f, hi, le_rfl] using hsame i (mem_univ i)
    _ = ∏ i, V i i := by simp only [Equiv.Perm.one_apply]

end Matrix
