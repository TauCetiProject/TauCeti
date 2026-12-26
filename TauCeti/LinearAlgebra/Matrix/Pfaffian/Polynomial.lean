/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.ComputeDegree

/-!
# The Pfaffian of a linear matrix pencil

For square matrices `A` and `B` over a commutative ring, indexed by a finite linear order of
cardinality `n`, the Pfaffian of the pencil `X • A + B` over `R[X]` has degree at most `n / 2`,
and its coefficient of `X ^ (n / 2)` is the Pfaffian of `A`. Each perfect matching contributes a
product of `n / 2` entries of the pencil, each of degree at most one. These are the Pfaffian
analogues of `Polynomial.natDegree_det_X_add_C_le` and `Polynomial.coeff_det_X_add_C_card`.

## Main results

* `Polynomial.natDegree_pfaffian_X_add_C_le`: the Pfaffian of `X • A + B` has degree at most
  `n / 2`.
* `Polynomial.coeff_pfaffian_X_add_C_card_div_two`: its coefficient of `X ^ (n / 2)` is the
  Pfaffian of `A`.
-/

public section

open AddMonoidAlgebra Finset Matrix TauCeti

namespace Polynomial

variable {α R : Type*} [Fintype α] [LinearOrder α] [CommRing R]

/-- The Pfaffian of the matrix pencil `X • A + B` has degree at most half the size of the
matrices. -/
theorem natDegree_pfaffian_X_add_C_le (A B : Matrix α α R) :
    natDegree (((X : R[X]) • A.map C + B.map C : Matrix α α R[X]).pfaffian) ≤
      Fintype.card α / 2 := by
  rw [pfaffian_def]
  refine natDegree_sum_le_of_forall_le _ _ fun D _ ↦ ?_
  rw [← C_1, ← C_neg, ← C_pow, PerfectMatching.weight_def, ← prod_filter]
  refine (natDegree_C_mul_le _ _).trans <| (natDegree_prod_le _ _).trans ?_
  rw [← D.card_arcs, Fintype.card_subtype, card_eq_sum_ones]
  refine sum_le_sum fun x _ ↦ ?_
  dsimp only [Matrix.add_apply, Matrix.smul_apply, map_apply, smul_eq_mul]
  compute_degree

/-- The coefficient of `X ^ (n / 2)` in the Pfaffian of the matrix pencil `X • A + B` of size `n`
is the Pfaffian of `A`. -/
theorem coeff_pfaffian_X_add_C_card_div_two (A B : Matrix α α R) :
    coeff (((X : R[X]) • A.map C + B.map C : Matrix α α R[X]).pfaffian) (Fintype.card α / 2) =
      A.pfaffian := by
  rw [pfaffian_def, pfaffian_def, finsetSum_coeff]
  refine sum_congr rfl fun D _ ↦ ?_
  rw [← C_1, ← C_neg, ← C_pow, coeff_C_mul]
  congr 1
  simp only [PerfectMatching.weight_def, ← prod_filter]
  -- Each of the `n / 2` factors has degree at most one, so the coefficient of `X ^ (n / 2)` in
  -- their product is the product of their coefficients of `X`.
  have h := coeff_prod_of_natDegree_le (s := {x | x < D.val x})
    (fun x ↦ ((X : R[X]) • A.map C + B.map C) x (D.val x)) 1 fun x _ ↦ by
      dsimp only [Matrix.add_apply, Matrix.smul_apply, map_apply, smul_eq_mul]
      compute_degree
  rw [mul_one, ← Fintype.card_subtype, D.card_arcs] at h
  rw [h]
  refine prod_congr rfl fun x _ ↦ ?_
  simp [coeff_C]

end Polynomial
