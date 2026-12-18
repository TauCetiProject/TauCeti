/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Module.BigOperators
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.LinearAlgebra.Matrix.Alternating.Basic
import TauCeti.LinearAlgebra.Matrix.Congruence

/-!
# Two-forms under a linear change of generators

Let `ν` be anticommuting elements of square zero in an algebra, such as the generators of an
exterior algebra, and let `μₖ = ∑ᵢ Bᵢₖ νᵢ` for a matrix `B`, square or not. The two-form with
alternating coefficient matrix `M` in the `μₖ` is the two-form with coefficient matrix `B M Bᵀ` in
the `νᵢ`: a linear change of generators acts on coefficient matrices of two-forms by congruence.
This is how the Pfaffian transforms under congruence, in
`TauCeti.LinearAlgebra.Matrix.Pfaffian.Congruence`.

## Main results

* `Matrix.sum_apply_smul_mul_eq_sum_lt_sub_transpose`: a two-form given by an arbitrary coefficient
  matrix `C` over all pairs has the coefficients `C - Cᵀ` over the increasing pairs.
* `Matrix.sum_sub_transpose_apply_smul_mul`: replacing `C` by `C - Cᵀ` doubles the two-form.
* `Matrix.sum_lt_mul_mul_transpose_apply_smul_mul`: a linear change of anticommuting generators
  transforms the coefficient matrix of a two-form by congruence.
-/

public section

open Finset

namespace Matrix

variable {α β R : Type*} [CommRing R]

/-- Let `ν` be anticommuting elements of square zero in an `R`-algebra. The two-form
`∑ i j, C i j • (ν i * ν j)` over all pairs of indices, for an arbitrary square matrix `C`, is the
two-form over the pairs `i < j` with the antisymmetrized coefficients `C - Cᵀ`. -/
theorem sum_apply_smul_mul_eq_sum_lt_sub_transpose [Fintype β] [LinearOrder β] {A : Type*} [Ring A]
    [Algebra R A] (C : Matrix β β R) {ν : β → A} (hν : ∀ i j, ν i * ν j + ν j * ν i = 0)
    (hν₀ : ∀ i, ν i * ν i = 0) :
    ∑ p : β × β, C p.1 p.2 • (ν p.1 * ν p.2) =
      ∑ p ∈ ({p | p.1 < p.2} : Finset (β × β)), (C - Cᵀ) p.1 p.2 • (ν p.1 * ν p.2) := by
  rw [TauCeti.sum_univ_prod_eq_sum_lt_add_swap _ fun i ↦ by simp [hν₀]]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [Prod.fst_swap, Prod.snd_swap, eq_neg_of_add_eq_zero_left (hν p.2 p.1), smul_neg,
    ← sub_eq_add_neg, ← sub_smul, Matrix.sub_apply, Matrix.transpose_apply]

/-- Let `ν` be anticommuting elements of an `R`-algebra. Antisymmetrizing the coefficient matrix of
the two-form `∑ i j, C i j • (ν i * ν j)` doubles it. -/
theorem sum_sub_transpose_apply_smul_mul [Fintype β] {A : Type*} [Ring A] [Algebra R A]
    (C : Matrix β β R) {ν : β → A} (hν : ∀ i j, ν i * ν j + ν j * ν i = 0) :
    ∑ p : β × β, (C - Cᵀ) p.1 p.2 • (ν p.1 * ν p.2) =
      (2 : R) • ∑ p : β × β, C p.1 p.2 • (ν p.1 * ν p.2) := by
  have h : ∑ p : β × β, Cᵀ p.1 p.2 • (ν p.1 * ν p.2) =
      -∑ p : β × β, C p.1 p.2 • (ν p.1 * ν p.2) := by
    rw [← (Equiv.prodComm _ _).sum_comp, ← sum_neg_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, transpose_apply,
      eq_neg_of_add_eq_zero_left (hν p.2 p.1), smul_neg]
  simp only [Matrix.sub_apply, sub_smul, sum_sub_distrib, h, sub_neg_eq_add, two_smul]

/-- **Two-forms under a linear change of generators.** Let `ν` be anticommuting elements of
square zero in an `R`-algebra, such as the generators of an exterior algebra. The two-form with
alternating coefficient matrix `M` in the combinations `μₖ = ∑ᵢ Bᵢₖ νᵢ` is the two-form with
coefficient matrix `B * M * Bᵀ` in the `νᵢ`. The matrix `B` need not be square. -/
theorem sum_lt_mul_mul_transpose_apply_smul_mul [Fintype α] [LinearOrder α] [Fintype β]
    [LinearOrder β] {A : Type*} [Ring A] [Algebra R A] (B : Matrix β α R) (M : Matrix α α R)
    (hM : Mᵀ = -M) (hM₀ : ∀ i, M i i = 0) {ν : β → A}
    (hν : ∀ i j, ν i * ν j + ν j * ν i = 0) (hν₀ : ∀ i, ν i * ν i = 0) :
    ∑ p ∈ ({p | p.1 < p.2} : Finset (β × β)), (B * M * Bᵀ) p.1 p.2 • (ν p.1 * ν p.2) =
      ∑ p ∈ ({p | p.1 < p.2} : Finset (α × α)),
        M p.1 p.2 • ((∑ i, B i p.1 • ν i) * ∑ i, B i p.2 • ν i) := by
  -- `M = U - Uᵀ` for its strictly upper triangular part `U`.
  set U : Matrix α α R := of fun k l ↦ if k < l then M k l else 0
  have hU : B * M * Bᵀ = B * U * Bᵀ - (B * U * Bᵀ)ᵀ := by
    have : M = U - Uᵀ := ext_of_lt_of_transpose_eq_neg hM
      (by rw [transpose_sub, transpose_transpose, neg_sub]) hM₀ (fun i ↦ by simp [U])
      fun k l h ↦ by simp [U, h, h.not_gt, Function.swap]
    rw [this, transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc, Matrix.mul_assoc]
  -- the entries of `B * U * Bᵀ`, as a sum over pairs of indices
  have hBUB (i j : β) :
      (B * U * Bᵀ) i j = ∑ kl : α × α, B i kl.1 * U kl.1 kl.2 * B j kl.2 := by
    simpa only [Fintype.sum_prod_type] using mul_mul_transpose_apply B U B i j
  symm
  calc _ = ∑ kl : α × α, U kl.1 kl.2 • ((∑ i, B i kl.1 • ν i) * ∑ i, B i kl.2 • ν i) := by
        rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp [U, ite_smul]
    _ = ∑ kl : α × α, ∑ ij : β × β,
          (B ij.1 kl.1 * U kl.1 kl.2 * B ij.2 kl.2) • (ν ij.1 * ν ij.2) := by
        refine sum_congr rfl fun kl _ ↦ ?_
        rw [Fintype.sum_prod_type, sum_mul_sum, smul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [smul_sum]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [smul_mul_smul, smul_smul]
        congr 1
        ring
    -- exchange the pairs `(k, l)` and `(i, j)`
    _ = ∑ ij : β × β, (B * U * Bᵀ) ij.1 ij.2 • (ν ij.1 * ν ij.2) := by
        rw [sum_comm]
        simp_rw [hBUB, sum_smul]
    _ = _ := by rw [sum_apply_smul_mul_eq_sum_lt_sub_transpose _ hν hν₀, hU]

end Matrix
