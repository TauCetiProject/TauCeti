/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Minor
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The determinant of `M + t • 1` as a sum of principal minors

For a square matrix `M` over a commutative ring and a scalar `t`, the determinant of `M + t • 1`
is `∑ s, t ^ (n - #s) * M.principalMinor s`, where `n` is the size of `M` and `s` runs over all
sets of indices. For a matrix `A` on an arbitrary index type and a finite set `S` of indices,
the same expansion of the restriction `A_S` runs over the subsets of `S`. Over an ordered
commutative ring this gives a lower bound: if every principal minor of `M` on a subset of `s` is
nonnegative and `0 ≤ t`, then the principal minor of `M + t • 1` on `s` is at least `t ^ #s`, the
term of the empty minor. Before the terms are grouped into minors, `det (A - x • 1)` is a sum over
permutations `σ` and sets `S` of positions where the factor `A (σ i) i` is taken.

The expansion comes from Mathlib's `Matrix.charpoly_coeff_eq_sum_minors`, the coefficients of the
characteristic polynomial as signed sums of principal minors.

## Main statements

* `Matrix.det_add_smul_one_eq_sum_principalMinor`: the expansion of `det (M + t • 1)` into the
  principal minors of `M`.
* `Matrix.det_submatrix_add_smul_one_eq_sum_principalMinor`: the expansion of `det (A_S + t • 1)`
  into the principal minors of `A` on the subsets of a finite set `S`.
* `Matrix.pow_card_le_principalMinor_add_smul_one`: if every principal minor of `M` on a subset
  of `s` is nonnegative and `0 ≤ t`, then `t ^ #s ≤ (M + t • 1).principalMinor s`.
* `Matrix.det_sub_smul_one_eq_sum`: the expansion of `det (A - x • 1)` over permutations and
  sets of positions.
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
  -- The coefficient of `X ^ (card ι - k)` in the characteristic polynomial of `-M` is the sum
  -- of the principal minors of `M` of size `k`.
  have hcoeff (k : ℕ) (hk : k ≤ Fintype.card ι) :
      (-M).charpoly.coeff (Fintype.card ι - k) =
        ∑ s ∈ univ.powersetCard k, M.principalMinor s := by
    rw [charpoly_coeff_eq_sum_minors (-M) k hk, mul_sum]
    refine sum_congr rfl fun s hs ↦ ?_
    -- The submatrix on `s` has `k` rows, so its determinant is `(-1) ^ k` times the minor.
    have hdet : ((-M).submatrix (Subtype.val : s → ι) Subtype.val).det =
        (-1) ^ k * M.principalMinor s := by
      simp [principalMinor_def, submatrix_neg, det_neg, (mem_powersetCard.mp hs).2]
    -- The two signs `(-1) ^ k` cancel.
    rw [hdet, ← mul_assoc, ← mul_pow]
    simp
  calc (M + t • 1).det = (-M).charpoly.eval t := by
        rw [eval_charpoly, add_comm]
        simp only [scalar_apply, smul_one_eq_diagonal, sub_neg_eq_add]
    _ = ∑ k ∈ range (Fintype.card ι + 1), (-M).charpoly.coeff k * t ^ k :=
        eval_eq_sum_range' ((charpoly_natDegree_eq_dim (-M)).trans_lt (Nat.lt_succ_self _)) t
    _ = ∑ k ∈ range (Fintype.card ι + 1),
          (-M).charpoly.coeff (Fintype.card ι - k) * t ^ (Fintype.card ι - k) := by
        rw [← sum_range_reflect, Nat.add_sub_cancel]
    _ = ∑ k ∈ range (Fintype.card ι + 1), ∑ s ∈ univ.powersetCard k,
          t ^ (Fintype.card ι - #s) * M.principalMinor s :=
        sum_congr rfl fun k hk ↦ by
          rw [hcoeff k (Nat.lt_succ_iff.mp (mem_range.mp hk)), sum_mul]
          exact sum_congr rfl fun s hs ↦ by rw [(mem_powersetCard.mp hs).2, mul_comm]
    _ = ∑ s : Finset ι, t ^ (Fintype.card ι - #s) * M.principalMinor s := by
        rw [← powerset_univ, sum_powerset, card_univ]

/-- For a finite set `S` of indices, the determinant of `A_S + t • 1`, where `A_S` is the
restriction of `A` to the rows and columns in `S`, is the sum over the subsets `s` of `S` of
`t ^ (#S - #s)` times the principal minor of `A` on `s`. -/
theorem det_submatrix_add_smul_one_eq_sum_principalMinor [CommRing R] (A : Matrix ι ι R)
    (S : Finset ι) (t : R) :
    (A.submatrix (Subtype.val : S → ι) Subtype.val + t • 1).det =
      ∑ s ∈ S.powerset, t ^ (#S - #s) * A.principalMinor s := by
  let e : S ↪ ι := Function.Embedding.subtype (· ∈ S)
  rw [det_add_smul_one_eq_sum_principalMinor, Fintype.card_coe]
  -- Reindex the finite subsets of `S` by their images under the subtype embedding `e`.
  refine sum_nbij' (fun u ↦ u.map e) (fun s ↦ s.subtype (· ∈ S))
    (fun u _ ↦ mem_powerset.mpr fun _ hx ↦ property_of_mem_map_subtype u hx)
    (fun _ _ ↦ mem_univ _) (fun u _ ↦ ?_)
    (fun s hs ↦ subtype_map_of_mem fun _ hx ↦ mem_powerset.mp hs hx) (fun u _ ↦ ?_)
  · ext x
    simp [e]
  · rw [card_map]
    exact congrArg (t ^ (#S - #u) * ·) (principalMinor_submatrix A e u)

/-- If every principal minor of `M` on a subset of `s` is nonnegative and `0 ≤ t`, then the
principal minor of `M + t • 1` on `s` is at least `t ^ #s`. -/
theorem pow_card_le_principalMinor_add_smul_one [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {M : Matrix ι ι R} {s : Finset ι} (hM : ∀ u ⊆ s, 0 ≤ M.principalMinor u) {t : R}
    (ht : 0 ≤ t) : t ^ #s ≤ (M + t • 1).principalMinor s := by
  -- The principal minor of `M + t • 1` on `s` is the determinant of `M_s + t • 1`.
  have hsub : (M + t • 1).principalMinor s =
      (M.submatrix (Subtype.val : s → ι) Subtype.val + t • 1).det := by
    simp [principalMinor_def, submatrix_add, submatrix_smul, submatrix_one, Subtype.val_injective]
  calc t ^ #s = t ^ (#s - #(∅ : Finset ι)) * M.principalMinor ∅ := by
        rw [card_empty, Nat.sub_zero, principalMinor_empty, mul_one]
    _ ≤ ∑ u ∈ s.powerset, t ^ (#s - #u) * M.principalMinor u :=
        single_le_sum (f := fun u ↦ t ^ (#s - #u) * M.principalMinor u)
          (fun u hu ↦ mul_nonneg (pow_nonneg ht _) (hM u (mem_powerset.mp hu)))
          (empty_mem_powerset s)
    _ = (M + t • 1).principalMinor s := by
        rw [hsub, det_submatrix_add_smul_one_eq_sum_principalMinor]

/-- `det (A - x • 1)` expanded over permutations `σ` and over the set `S` of positions `i` where
the factor `A (σ i) i` is taken rather than `-x δ_{σ i, i}`. -/
theorem det_sub_smul_one_eq_sum [Fintype ι] [CommRing R] (A : Matrix ι ι R) (x : R) :
    (A - x • 1).det = ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : R) *
      ∑ S : Finset ι, (∏ i ∈ S, A (σ i) i) * ∏ i ∈ Sᶜ, -x * if σ i = i then 1 else 0 := by
  rw [det_apply']
  refine sum_congr rfl fun σ _ ↦ congrArg _ ?_
  simp_rw [Matrix.sub_apply, sub_eq_add_neg]
  rw [Fintype.prod_add]
  refine sum_congr rfl fun S _ ↦ congrArg _ (prod_congr rfl fun i _ ↦ ?_)
  by_cases h : σ i = i <;> simp [h]

end Matrix
