/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.AlgebraicCircuit.Basic
public import TauCeti.LinearAlgebra.Matrix.Permutation
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Linarith

/-!
# Circuits for the permutation-matrix indicator

The permutation-matrix indicator `Matrix.permIndicator` of a square matrix of polynomials is,
at a `0`/`1` matrix, `1` at the permutation matrices and `0` elsewhere; witnesses of Valiant's
class `VNP` that sum over permutations multiply by it. This file bounds its size and degree for
such witnesses: over `m` indices, with every entry a variable or a constant, it is computed with
`12 (m + 1) ^ 3` gates (`TauCeti.computes_permIndicator`), and with entries of total degree at
most one it has total degree at most `2 m (m + 1)` (`Matrix.totalDegree_permIndicator_le`).

## Main declarations

* `TauCeti.computes_permIndicator`: a gate count for the permutation-matrix indicator.
* `Matrix.totalDegree_permIndicator_le`: a total degree bound for the permutation-matrix
  indicator.
-/

public section

open MvPolynomial Finset TauCeti

variable {ι V R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

namespace TauCeti

/-- One row or column factor `∑_t F t ∏_{u ≠ t} (1 - F u)` of `Matrix.permIndicator`, over
`m` inputs `F t`, is computed with `m (6 m + 4) + 1` gates. -/
private theorem computes_sum_mul_prod_erase_one_sub {F : ι → MvPolynomial V R}
    (hF : ∀ t, Computes (F t) 1) :
    Computes (∑ t, F t * ∏ u ∈ univ.erase t, (1 - F u))
      (Fintype.card ι * (6 * Fintype.card ι + 4) + 1) := by
  refine ((univ : Finset ι).computes_sum (t := fun _ ↦ 6 * Fintype.card ι + 3)
    fun t _ ↦ ?_).mono (by simp [card_univ])
  have hcard := card_le_univ (univ.erase t)
  refine ((hF t).mul (((univ.erase t).computes_prod (t := fun _ ↦ 5) fun u _ ↦ by
    simpa using (computes_C (V := V) (1 : R)).sub (hF u)).mono
      (t := 6 * Fintype.card ι + 1) ?_)).mono (by omega)
  simp only [sum_const, smul_eq_mul]
  omega

/-- Over `m` indices, the permutation-matrix indicator of a matrix whose entries are variables
or constants is computed with `12 (m + 1) ^ 3` gates. -/
theorem computes_permIndicator {M : Matrix ι ι (MvPolynomial V R)}
    (hM : ∀ a t, Computes (M a t) 1) :
    Computes M.permIndicator (12 * (Fintype.card ι + 1) ^ 3) := by
  rw [Matrix.permIndicator_apply]
  -- The product of the row factors, and that of the column factors.
  have hprod : ∀ F : ι → ι → MvPolynomial V R, (∀ a t, Computes (F a t) 1) →
      Computes (∏ a, ∑ t, F a t * ∏ u ∈ univ.erase t, (1 - F a u))
        (Fintype.card ι * (Fintype.card ι * (6 * Fintype.card ι + 4) + 2) + 1) := fun F hF ↦
    ((univ : Finset ι).computes_prod
      (t := fun _ ↦ Fintype.card ι * (6 * Fintype.card ι + 4) + 1) fun a _ ↦
        computes_sum_mul_prod_erase_one_sub (hF a)).mono (by simp [card_univ])
  refine ((hprod M hM).mul (hprod (fun t a ↦ M a t) fun t a ↦ hM a t)).mono ?_
  nlinarith [sq_nonneg (Fintype.card ι)]

end TauCeti

namespace Matrix

/-- A row or column factor of `Matrix.permIndicator` over `m` inputs has total degree at most
`m + 1` when its inputs have degree at most one. -/
private theorem totalDegree_sum_mul_prod_erase_one_sub_le {F : ι → MvPolynomial V R}
    (hF : ∀ t, (F t).totalDegree ≤ 1) :
    (∑ t, F t * ∏ u ∈ univ.erase t, (1 - F u)).totalDegree ≤ Fintype.card ι + 1 := by
  refine totalDegree_finsetSum_le fun t _ ↦ ?_
  have hprod : (∏ u ∈ univ.erase t, (1 - F u)).totalDegree ≤ Fintype.card ι := by
    refine (totalDegree_finsetProd _ _).trans ((sum_le_sum (g := fun _ ↦ 1) fun u _ ↦ ?_).trans ?_)
    · exact (totalDegree_sub _ _).trans (max_le (by simp) (hF u))
    · simp
  have := (totalDegree_mul (F t) _).trans (add_le_add (hF t) hprod)
  omega

/-- Over `m` indices, the permutation-matrix indicator of a matrix whose entries have total
degree at most one has total degree at most `2 m (m + 1)`. -/
theorem totalDegree_permIndicator_le {M : Matrix ι ι (MvPolynomial V R)}
    (hM : ∀ a t, (M a t).totalDegree ≤ 1) :
    M.permIndicator.totalDegree ≤ 2 * Fintype.card ι * (Fintype.card ι + 1) := by
  rw [permIndicator_apply]
  have hprod : ∀ F : ι → ι → MvPolynomial V R, (∀ a t, (F a t).totalDegree ≤ 1) →
      (∏ a, ∑ t, F a t * ∏ u ∈ univ.erase t, (1 - F a u)).totalDegree ≤
        Fintype.card ι * (Fintype.card ι + 1) := by
    intro F hF
    refine (totalDegree_finsetProd _ _).trans ((sum_le_sum fun a _ ↦
      totalDegree_sum_mul_prod_erase_one_sub_le (hF a)).trans ?_)
    simp [card_univ]
  refine (totalDegree_mul _ _).trans
    ((add_le_add (hprod M hM) (hprod (fun t a ↦ M a t) fun t a ↦ hM a t)).trans_eq ?_)
  ring

end Matrix
