/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Inductions
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic

import TauCeti.Algebra.Polynomial.DivX

import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Polynomial.Tower
import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-!
# The adjugate from the positive-degree characteristic coefficients

The formula `Matrix.adjugate_eq_smul_aeval_charpoly_divX` recovers the actual adjugate from
the positive-degree characteristic coefficients, even for singular matrices.
Thus `AlgHom.adjugate_mem_range_of_charpoly_coeff_succ_mem_range` descends the adjugate without
having to lift the determinant, and `Commute.adjugate_left` shows that the adjugate commutes with
every matrix commuting with the original one.

## References

The signed evaluation formula for the actual adjugate is proved independently.
The related determinant multiplier theorem is `New.exists_adjugate_of_charpoly_mem` in
[ShortProof], `grh-lean` (https://github.com/lsernau/grh-lean),
file `grh/src/Lib/General/LinearAlgebra/Eigenvalues.lean` at commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC).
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
    rw [← divX_map, ← hmul, divX_mul_X_sub_C]
  have heval : aeval M M.charpoly.divX = N.coeff 0 := by
    rw [aeval_def, ← eval_map, hdiv]
    simp only [eval_add, eval_mul_X_sub_C, eval_C, zero_add]
  have hcoeff : N.coeff 0 = (-M).adjugate := by
    have hscalar : Matrix.scalar n (0 : R) = 0 := map_zero (Matrix.scalar n)
    rw [coeff_zero_eq_eval_zero]
    calc
      _ = (evalRingHom (0 : R)).mapMatrix M.charmatrix.adjugate := by
        simpa only [N, hscalar, RingHom.mapMatrix_apply, coe_evalRingHom] using
          matPolyEquiv_eval_eq_map M.charmatrix.adjugate (0 : R)
      _ = _ := by
        -- Evaluate the characteristic matrix at zero before taking its adjugate.
        rw [RingHom.map_adjugate, RingHom.mapMatrix_apply, coe_evalRingHom,
          Matrix.map_eval_charmatrix, hscalar, zero_sub]
  -- Replace the adjugate of `-M` and cancel the two powers of `-1`.
  rw [heval, hcoeff, ← neg_one_smul R M, Matrix.adjugate_smul, smul_smul, ← mul_pow]
  simp only [neg_mul_neg, one_mul, one_pow, one_smul]

/-- A matrix commuting with `A` commutes with the adjugate of `A`, which is a polynomial in `A`
(`Matrix.adjugate_eq_smul_aeval_charpoly_divX`). No invertibility of `A` is needed. -/
theorem Commute.adjugate_left {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {A B : Matrix n n R} (h : Commute A B) : Commute A.adjugate B := by
  rw [Matrix.adjugate_eq_smul_aeval_charpoly_divX]
  exact (Algebra.commute_of_mem_adjoin_singleton_of_commute
    (aeval_mem_adjoin_singleton R A) h.symm).symm.smul_left _

/-- If the positive-degree characteristic coefficients of `ρ w` come from `B`, its adjugate
lies in the range of `ρ` without any assumption on the determinant. -/
theorem AlgHom.adjugate_mem_range_of_charpoly_coeff_succ_mem_range {B A n Λ : Type*}
    [CommRing B] [CommRing A] [Fintype n] [DecidableEq n] [Algebra B A] [Semiring Λ]
    [Algebra B Λ] (ρ : Λ →ₐ[B] Matrix n n A) {w : Λ}
    (hw : ∀ k : ℕ, (ρ w).charpoly.coeff (k + 1) ∈ (algebraMap B A).range) :
    (ρ w).adjugate ∈ ρ.range := by
  have hlift : (ρ w).charpoly.divX ∈ lifts (algebraMap B A) :=
    (lifts_iff_coeff_lifts _).2 fun k ↦ by
      rw [coeff_divX]
      exact Set.mem_range.mpr (RingHom.mem_range.mp (hw k))
  obtain ⟨Q, hQ⟩ := (mem_lifts _).1 hlift
  have heval : aeval (ρ w) (ρ w).charpoly.divX = ρ (aeval w Q) := by
    rw [← hQ, aeval_map_algebraMap, aeval_algHom_apply ρ]
  have hsign : algebraMap B A ((-1 : B) ^ (Fintype.card n - 1)) =
      (-1 : A) ^ (Fintype.card n - 1) := by
    simp only [map_pow, map_neg, map_one]
  refine (AlgHom.mem_range ρ).2 ⟨((-1 : B) ^ (Fintype.card n - 1)) • aeval w Q, ?_⟩
  rw [Matrix.adjugate_eq_smul_aeval_charpoly_divX, heval, map_smul ρ, ← hsign,
    IsScalarTower.algebraMap_smul]
