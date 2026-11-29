/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Polynomial.Tower

/-!
# The adjugate from the positive-degree characteristic coefficients

Using `Matrix.adjugate_mul` on the characteristic matrix,
`Matrix.adjugate_eq_smul_aeval_charpoly_divX` expresses the adjugate as a polynomial in the matrix.
Then `AlgHom.adjugate_mem_range_of_charpoly_coeff_succ_mem_range` uses
`Polynomial.lifts_iff_coeff_lifts` to descend the adjugate without lifting the determinant.
See ShortGRH §1.1(a) and ShortProof's `New.exists_adjugate_of_charpoly_mem` for the
related multiplier statement.
-/

public section

open Polynomial

/-- Over a commutative ring, the adjugate of `M` is the signed evaluation of
`M.charpoly.divX` at `M`. The formula also holds for singular matrices. -/
theorem Matrix.adjugate_eq_smul_aeval_charpoly_divX {R n : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] (M : Matrix n n R) :
    M.adjugate = ((-1 : R) ^ (Fintype.card n - 1)) • aeval M M.charpoly.divX := by
  let N : (Matrix n n R)[X] := matPolyEquiv M.charmatrix.adjugate
  have hmul : N * (X - C M) = M.charpoly.map (algebraMap R (Matrix n n R)) := by
    have h : M.charmatrix.adjugate * M.charmatrix = M.charpoly • (1 : Matrix n n R[X]) :=
      Matrix.adjugate_mul _
    simpa only [map_mul, Matrix.matPolyEquiv_charmatrix, matPolyEquiv_smul_one, N] using
      congrArg matPolyEquiv h
  have hdiv : M.charpoly.divX.map (algebraMap R (Matrix n n R)) =
      N.divX * (X - C M) + C (N.coeff 0) := by
    have hcoeff (k : ℕ) : (N * (X - C M)).coeff k =
        (M.charpoly.map (algebraMap R (Matrix n n R))).coeff k :=
      congrArg (fun p ↦ p.coeff k) hmul
    ext k : 2
    rw [coeff_map, coeff_divX, ← coeff_map, ← hcoeff]
    simp only [coeff_mul_X_sub_C, coeff_add]
    cases k with
    | zero =>
      simp only [mul_sub, coeff_sub, coeff_mul_X_zero, coeff_mul_C, coeff_divX,
        coeff_C_zero, zero_sub]
      exact sub_eq_neg_add _ _
    | succ k => simp only [coeff_mul_X_sub_C, coeff_divX, coeff_C_succ, add_zero]
  have heval : aeval M M.charpoly.divX = N.coeff 0 := by
    rw [aeval_def, ← eval_map, hdiv]
    simp only [eval_add, eval_mul_X_sub_C, eval_C, zero_add]
  have hzero : (evalRingHom (0 : R)).mapMatrix M.charmatrix = -M := by
    ext i j
    obtain rfl | hij := eq_or_ne i j <;> simp [Matrix.charmatrix_apply_ne, *]
  have hcoeff : N.coeff 0 = (-M).adjugate := by
    rw [← hzero, ← RingHom.map_adjugate]
    ext i j
    simp only [N, matPolyEquiv_coeff_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      coeff_zero_eq_eval_zero, coe_evalRingHom]
  -- Replace the adjugate of `-M` and cancel the two powers of `-1`.
  rw [heval, hcoeff, ← neg_one_smul R M, Matrix.adjugate_smul, smul_smul, ← mul_pow]
  simp only [neg_mul_neg, one_mul, one_pow, one_smul]

/-- If the positive-degree characteristic coefficients of `ρ w` come from `B`, its adjugate
lies in the range of `ρ` without any assumption on the determinant. -/
theorem AlgHom.adjugate_mem_range_of_charpoly_coeff_succ_mem_range {B A n Λ : Type*}
    [CommRing B] [CommRing A] [Fintype n] [DecidableEq n] [Algebra B A] [Semiring Λ]
    [Algebra B Λ] (ρ : Λ →ₐ[B] Matrix n n A) {w : Λ}
    (hw : ∀ k : ℕ, (ρ w).charpoly.coeff (k + 1) ∈ (algebraMap B A).range) :
    (ρ w).adjugate ∈ ρ.range := by
  obtain ⟨Q, hQ⟩ : ∃ Q : B[X], Q.map (algebraMap B A) = (ρ w).charpoly.divX :=
    (lifts_iff_coeff_lifts _).2 fun k ↦ by
      rw [coeff_divX]
      exact Set.mem_range.mpr (RingHom.mem_range.mp (hw k))
  have heval : aeval (ρ w) (ρ w).charpoly.divX = ρ (aeval w Q) := by
    rw [← hQ, aeval_map_algebraMap, aeval_algHom_apply ρ]
  have hsign : algebraMap B A ((-1 : B) ^ (Fintype.card n - 1)) =
      (-1 : A) ^ (Fintype.card n - 1) := by
    simp only [map_pow, map_neg, map_one]
  refine (AlgHom.mem_range ρ).2 ⟨((-1 : B) ^ (Fintype.card n - 1)) • aeval w Q, ?_⟩
  rw [Matrix.adjugate_eq_smul_aeval_charpoly_divX, heval, map_smul ρ, ← hsign,
    IsScalarTower.algebraMap_smul]
