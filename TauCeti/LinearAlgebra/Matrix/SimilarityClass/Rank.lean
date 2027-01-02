/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.RingTheory.Polynomial.Monic.Irreducible
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.LinearAlgebra.End.OrbitType.Charpoly
import TauCeti.LinearAlgebra.End.OrbitType.Realization
import TauCeti.LinearAlgebra.Matrix.AEval.Basic

/-!
# Similarity of matrices through ranks

Two square matrices over a field are similar as soon as they have the same characteristic polynomial
and the powers of `p(A)` and `p(B)` have the same ranks, for the monic irreducible factors `p` of
that polynomial. Only finitely many ranks occur: the exponents may be bounded by the size of the
matrices. So on the matrices with a given characteristic polynomial, the similarity classes are
separated by finitely many ranks. The field is arbitrary, and the characteristic polynomial need not
split.

## Main results

* `Matrix.isConj_iff_charpoly_eq_and_rank_eq`: the criterion.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Chapter IV, §2.
-/

public section

open Module Module.End Polynomial TauCeti.Polynomial

namespace Matrix

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- **Similarity through ranks.** Two square matrices `A` and `B` of size `n` over a field are
similar if and only if they have the same characteristic polynomial and `p(A) ^ i` and `p(B) ^ i`
have the same rank, for every monic irreducible factor `p` of it and every `i ≤ n`. -/
theorem isConj_iff_charpoly_eq_and_rank_eq {A B : Matrix n n K} :
    IsConj A B ↔ A.charpoly = B.charpoly ∧ ∀ p : MonicIrreducible K, p.val ∣ A.charpoly →
      ∀ i ≤ Fintype.card n, (aeval A p.val ^ i).rank = (aeval B p.val ^ i).rank := by
  have hlin (M : Matrix n n K) : toLinAlgEquiv' M = M.mulVecLin :=
    LinearMap.ext fun v ↦ by rw [toLinAlgEquiv'_apply, mulVecLin_apply]
  -- the ranks determine the dimensions of the kernels
  have hker (M : Matrix n n K) (p : K[X]) (i : ℕ) :
      (aeval M p ^ i).rank + finrank K (LinearMap.ker (aeval M.mulVecLin p ^ i)) =
        Fintype.card n := by
    have : aeval M.mulVecLin p ^ i = (aeval M p ^ i).mulVecLin := by
      rw [mulVecLin_pow, ← hlin, ← hlin, aeval_algHom_apply]
    rw [this, ← finrank_range_mulVecLin, LinearMap.finrank_range_add_finrank_ker,
      finrank_fintype_fun_eq_card]
  rw [TauCeti.isConj_matrix_iff_nonempty_linearEquiv, AEval'.nonempty_linearEquiv_iff,
    ← orbitType_eq_orbitType_iff, toLin'_apply', toLin'_apply']
  refine ⟨fun h ↦ ⟨?_, fun p _ i _ ↦ ?_⟩, fun ⟨hc, hr⟩ ↦ funext fun p ↦ ?_⟩
  · rw [← charpoly_mulVecLin, ← charpoly_mulVecLin, charpoly_eq_finprod_orbitType, h,
      ← charpoly_eq_finprod_orbitType]
  · have hA := hker A p.val i
    rw [finrank_ker_aeval_pow_eq_natDegree_mul_sum_orbitType, h,
      ← finrank_ker_aeval_pow_eq_natDegree_mul_sum_orbitType, ← hker B p.val i] at hA
    exact Nat.add_right_cancel hA
  by_cases hp : p.val ∣ A.charpoly
  · refine TauCeti.sigmaPartition_ext <| orbitType_parts_eq_of_finrank_ker _ p
      (Multiset.count_eq_zero.1 (Nat.Partition.count_parts_zero _)) fun i ↦ ?_
    rw [← finrank_ker_aeval_pow_eq_natDegree_mul_sum_orbitType]
    have h (i) (hi : i ≤ Fintype.card n) := by
      have hA := (hker A p.val i).trans (hker B p.val i).symm
      rw [hr p hp i hi] at hA
      exact Nat.add_left_cancel hA
    rcases le_total i (Fintype.card n) with hi | hi
    · exact h i hi
    · rw [← finrank_fintype_fun_eq_card K] at hi
      rw [ker_pow_eq_ker_pow_finrank_of_le hi, ker_pow_eq_ker_pow_finrank_of_le hi]
      exact h _ (finrank_fintype_fun_eq_card K).le
  · have h₀ {M : Matrix n n K} (hM : ¬ p.val ∣ M.charpoly) :
        (orbitType M.mulVecLin p).2.parts = 0 := by
      rwa [Nat.Partition.parts_eq_zero_iff, ← not_ne_iff, orbitType_fst_ne_zero_iff_dvd_charpoly,
        charpoly_mulVecLin]
    exact TauCeti.sigmaPartition_ext ((h₀ hp).trans (h₀ (hc ▸ hp)).symm)

end Matrix
