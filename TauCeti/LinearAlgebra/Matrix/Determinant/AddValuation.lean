/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.RingTheory.Valuation.AddValuation
import Mathlib.Algebra.BigOperators.WithTop

/-!
# Additive valuations of determinants

The valuation of the determinant is bounded below by any common lower bound for the
valuations of the terms in its permutation expansion.
-/

public section

variable {R Γ ι : Type*} [CommRing R] [LinearOrderedAddCommMonoidWithTop Γ]

/-- A common lower bound for all permutation sums bounds the valuation of the determinant. -/
theorem Matrix.le_addValuation_det_of_forall_perm [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (v : AddValuation R Γ) (b : Γ)
    (h : ∀ σ : Equiv.Perm ι, b ≤ ∑ i, v (A (σ i) i)) : b ≤ v A.det := by
  rw [Matrix.det_apply']
  apply AddValuation.map_le_sum
  intro σ _
  rw [AddValuation.map_mul, AddValuation.map_units_intCast, zero_add, AddValuation.map_prod]
  exact h σ

open Finset

/-- Row and column weights give an additive lower bound on each minor, even for
repeated rows or columns. -/
theorem Matrix.le_addValuation_det_submatrix_of_le_entry
    {K : Type*} [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι R) (v : AddValuation R (WithTop K))
    (b s : ι → K) (h : ∀ i j, ↑(b i - b j + s i) ≤ v (A i j))
    (row col : κ → ι) :
    ↑((∑ i, b (row i)) - (∑ i, b (col i)) + ∑ i, s (row i)) ≤
      v (A.submatrix row col).det := by
  apply Matrix.le_addValuation_det_of_forall_perm
  intro e
  refine le_trans ?_ (sum_le_sum (s := univ) (fun j _ ↦ h (row (e j)) (col j)))
  rw [← WithTop.coe_sum, sum_add_distrib, sum_sub_distrib,
    Equiv.sum_comp e (fun j ↦ b (row j)), Equiv.sum_comp e (fun j ↦ s (row j))]
