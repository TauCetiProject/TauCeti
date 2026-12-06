/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GramSize.Basic
public import TauCeti.LinearAlgebra.Matrix.LDU

/-!
# Sizes of inverses of block unitriangular matrices

In a `GramSize` filtration, back substitution bounds the size of an entry of a block
unitriangular inverse in terms of the distance between its blocks, not the number of
matrix rows. This is useful for removing a unipotent shear from a bounded representative:
the central block of a flag can be large without increasing the number of substitution steps.

The inverse-size application is `New.Floors.Size.hasMatrixSize_inv_of_mem_unipotentBelow` in
`grh/src/New/Spanning/Frames/TwoGauges.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

public section

open Finset

namespace TauCeti.GramSize

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A] [StarRing A]
  {J M : Matrix ι ι A} {S : GramSize J} {c : ℕ}

/-- Inverting a block unitriangular matrix costs at most `c + 1` per step in the block
ranking. For a given entry, only the strictly upper blocks between its row and column
blocks need to have size `c`. On or below the block diagonal the entries have size zero. -/
theorem inv_apply_mem_ofSize_of_blockUnitriangular {b : ι → ℕ}
    (hb : M.BlockUnitriangular b) (i j : ι)
    (hM : ∀ a k, b i ≤ b a → b a < b k → b k ≤ b j → M a k ∈ S.ofSize c) :
    M⁻¹ i j ∈ S.ofSize ((b j - b i) * (c + 1)) := by
  have hinv := hb.inv
  have hunit : IsUnit M.det := by simp [hb.det_eq_one]
  generalize hd : b j - b i = d
  induction d using Nat.strong_induction_on generalizing i with
  | ind d ih =>
    rcases lt_trichotomy (b i) (b j) with hij | hij | hij
    · -- Isolate the contribution from the identity diagonal block in `M * M⁻¹`.
      have hdpos : 0 < d := hd ▸ Nat.sub_pos_of_lt hij
      let T := (univ : Finset ι).erase i
      have hsum : (∑ a ∈ T, M i a * M⁻¹ a j) + M⁻¹ i j = 0 := by
        have h := congrFun (congrFun (Matrix.mul_nonsing_inv M hunit) i) j
        rw [Matrix.mul_apply, ← sum_erase_add _ _ (mem_univ i), hb.apply_of_eq rfl,
          Matrix.one_apply_eq, one_mul, Matrix.one_apply_ne (fun e ↦ hij.ne (congrArg b e))] at h
        exact h
      have hterm (a : ι) (ha : a ∈ T) : M i a * M⁻¹ a j ∈ S.ofSize (d * (c + 1) - 1) := by
        rcases lt_or_ge (b j) (b a) with haj | haj
        · rw [hinv.blockTriangular haj, mul_zero]
          exact S.zero_mem _
        by_cases hia : b i < b a
        · have hsmall : b j - b a < d := by omega
          have ha' := ih _ hsmall a (fun k t hk ↦ hM k t (hia.le.trans hk)) rfl
          refine S.mem_of_le (S.mul_mem (hM i a le_rfl hia haj) ha') ?_
          have hle := Nat.mul_le_mul_right (c + 1) (Nat.succ_le_of_lt hsmall)
          rw [Nat.succ_mul] at hle
          omega
        · have hzero : M i a = 0 := by
            rcases (le_of_not_gt hia).lt_or_eq with h | h
            · exact hb.blockTriangular h
            · rw [hb.apply_of_eq h.symm, Matrix.one_apply_ne (ne_of_mem_erase ha).symm]
          rw [hzero, zero_mul]
          exact S.zero_mem _
      have h := S.sum_mem T (fun a ↦ M i a * M⁻¹ a j)
        ((card_le_univ T).trans (Nat.le_succ _)) hterm
      rw [← neg_eq_of_add_eq_zero_right hsum]
      apply S.neg_mem_iff.mpr
      simpa only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_ne_zero hdpos.ne' (Nat.succ_ne_zero _)))] using h
    · rw [hinv.apply_of_eq hij]
      exact S.mem_matsOfSize.mp (S.one_mem_matsOfSize _) i j
    · rw [hinv.blockTriangular hij]
      exact S.zero_mem _

end TauCeti.GramSize
