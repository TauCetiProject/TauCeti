/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.RingTheory.Valuation.AddValuation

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
