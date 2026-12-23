/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.RingTheory.Valuation.AddValuation
public import TauCeti.Algebra.Order.BigOperators.Fin
import Mathlib.Algebra.BigOperators.WithTop
import Mathlib.Tactic.Linarith

/-!
# Additive valuations of determinants

Affine lower bounds on the entries of each row give a determinant bound independent
of the row order. Column weights allow shifts of individual columns.
-/

public section

open Finset
variable {R Γ : Type*} [CommRing R] [LinearOrderedAddCommMonoidWithTop Γ] {n : ℕ}

variable {ι : Type*}

/-- A common lower bound for all permutation sums bounds the valuation of the determinant. -/
theorem Matrix.le_addValuation_det_of_forall_perm [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (v : AddValuation R Γ) (b : Γ)
    (h : ∀ σ : Equiv.Perm ι, b ≤ ∑ i, v (A (σ i) i)) : b ≤ v A.det := by
  rw [Matrix.det_apply']
  apply AddValuation.map_le_sum
  intro σ _
  rw [AddValuation.map_mul, AddValuation.map_units_intCast, zero_add, AddValuation.map_prod]
  exact h σ

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Affine row bounds with an extra weight per column give a determinant bound. -/
theorem Matrix.le_addValuation_det_of_affine_add_le
    (A : Matrix (Fin n) (Fin n) R) (v : AddValuation R (WithTop K))
    (b s d : Fin n → K)
    (h : ∀ i j, ↑(b i + (j.val : K) * s i + d j) ≤ v (A i j)) :
    ↑((∑ i, b i) + ((n : K) - 1) / 2 * ∑ i, s i - (∑ i, ∑ j, |s i - s j|) / 4 +
      ∑ i, d i) ≤ v A.det := by
  apply Matrix.le_addValuation_det_of_forall_perm
  intro σ
  have hb := Fin.sum_sub_sum_abs_sub_le_sum_mul (s ∘ σ)
  simp only [Function.comp_apply] at hb
  have hs (i : Fin n) : (∑ j, |s (σ i) - s (σ j)|) = ∑ j, |s (σ i) - s j| :=
    Equiv.sum_comp σ (fun j ↦ |s (σ i) - s j|)
  simp_rw [hs] at hb
  rw [Equiv.sum_comp σ s, Equiv.sum_comp σ (fun i ↦ ∑ j, |s i - s j|)] at hb
  refine le_trans ?_ (sum_le_sum (s := univ) (fun j _ ↦ h (σ j) j))
  rw [← WithTop.coe_sum, WithTop.coe_le_coe, sum_add_distrib, sum_add_distrib,
    Equiv.sum_comp σ b]
  linarith

/-- A lower bound for the determinant when the entry bounds vary affinely along each row. -/
theorem Matrix.le_addValuation_det_of_affine_le
    (A : Matrix (Fin n) (Fin n) R) (v : AddValuation R (WithTop K))
    (b s : Fin n → K)
    (h : ∀ i j, ↑(b i + (j.val : K) * s i) ≤ v (A i j)) :
    ↑((∑ i, b i) + ((n : K) - 1) / 2 * ∑ i, s i - (∑ i, ∑ j, |s i - s j|) / 4) ≤ v A.det := by
  simpa using Matrix.le_addValuation_det_of_affine_add_le A v b s (fun _ ↦ 0)
    (by simpa using h)
