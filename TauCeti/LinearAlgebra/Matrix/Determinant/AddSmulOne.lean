/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import TauCeti.LinearAlgebra.Matrix.Minor
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The determinant of `M + t • 1` as a sum of principal minors

For a square matrix `M` over a commutative ring and a scalar `t`, the determinant of `M + t • 1`
is `∑ s, t ^ (n - #s) * M.principalMinor s`, where `n` is the size of `M` and `s` runs over all
sets of indices. Over an ordered commutative ring this gives a lower bound: if every principal
minor of `M` on a subset of `s` is nonnegative and `0 ≤ t`, then the principal minor of
`M + t • 1` on `s` is at least `t ^ #s`, the term of the empty minor.

The expansion comes from Mathlib's `Matrix.charpoly_coeff_eq_sum_minors`, the coefficients of the
characteristic polynomial as signed sums of principal minors.

## Main statements

* `Matrix.det_add_smul_one_eq_sum_principalMinor`: the expansion of `det (M + t • 1)` into the
  principal minors of `M`.
* `Matrix.pow_card_le_principalMinor_add_smul_one`: if every principal minor of `M` on a subset
  of `s` is nonnegative and `0 ≤ t`, then `t ^ #s ≤ (M + t • 1).principalMinor s`.
-/

public section

open Finset Polynomial

namespace Matrix

variable {ι R : Type*} [DecidableEq ι]

/-- The determinant of `M + t • 1` is the sum over all sets `s` of indices of
`t ^ (n - #s)` times the principal minor of `M` on `s`, where `n` is the number of indices. -/
theorem det_add_smul_one_eq_sum_principalMinor [Fintype ι] [CommRing R] (M : Matrix ι ι R)
    (t : R) :
    (M + t • 1).det = ∑ s : Finset ι, t ^ (Fintype.card ι - #s) * M.principalMinor s := by
  nontriviality R
  have hev : (M + t • 1).det = (-M).charpoly.eval t := by
    rw [eval_charpoly, scalar_apply, sub_neg_eq_add, add_comm, smul_one_eq_diagonal]
  rw [hev, eval_eq_sum_range'
      ((charpoly_natDegree_eq_dim (-M)).trans_lt (Fintype.card ι).lt_succ_self),
    ← sum_range_reflect, ← powerset_univ, sum_powerset, card_univ, Nat.succ_sub_one]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ Fintype.card ι := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [charpoly_coeff_eq_sum_minors (-M) j hjn, mul_sum, sum_mul]
  refine sum_congr rfl fun s hs ↦ ?_
  have hsj : #s = j := (mem_powersetCard.mp hs).2
  rw [submatrix_neg, Pi.neg_apply, Pi.neg_apply, det_neg, Fintype.card_coe, hsj,
    principalMinor_def, ← mul_assoc, ← mul_pow]
  ring

/-- If every principal minor of `M` on a subset of `s` is nonnegative and `0 ≤ t`, then the
principal minor of `M + t • 1` on `s` is at least `t ^ #s`. -/
theorem pow_card_le_principalMinor_add_smul_one [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {M : Matrix ι ι R} {s : Finset ι} (hM : ∀ u ⊆ s, 0 ≤ M.principalMinor u) {t : R}
    (ht : 0 ≤ t) : t ^ #s ≤ (M + t • 1).principalMinor s := by
  let e : s ↪ ι := Function.Embedding.subtype (· ∈ s)
  have hsub : (M + t • 1).principalMinor s = (M.submatrix e e + t • 1).det := by
    rw [principalMinor_def, submatrix_add, submatrix_smul, Pi.add_apply, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, submatrix_one _ Subtype.val_injective,
      Function.Embedding.coe_subtype]
  rw [hsub, det_add_smul_one_eq_sum_principalMinor, Fintype.card_coe]
  calc t ^ #s = t ^ (#s - #(∅ : Finset s)) * (M.submatrix e e).principalMinor ∅ := by
        rw [card_empty, Nat.sub_zero, principalMinor_empty, mul_one]
    _ ≤ ∑ u : Finset s, t ^ (#s - #u) * (M.submatrix e e).principalMinor u :=
      single_le_sum (f := fun u : Finset s ↦ t ^ (#s - #u) * (M.submatrix e e).principalMinor u)
        (fun u _ ↦ mul_nonneg (pow_nonneg ht _) (by
          rw [principalMinor_submatrix]
          exact hM _ fun _ ↦ property_of_mem_map_subtype u))
        (mem_univ ∅)

end Matrix
