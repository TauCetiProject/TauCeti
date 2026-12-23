/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.Cometric
public import TauCeti.Combinatorics.AssociationScheme.Hamming.Eigenmatrices
import TauCeti.Data.Fin.Basic
import TauCeti.InformationTheory.Hamming

/-!
# The Hamming scheme is cometric

The two eigenmatrices coincide, so the Krein parameters are the intersection numbers.
The cometric conditions then follow by changing one letter at a time.
-/

public section

namespace TauCeti

open Finset

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- The Hamming scheme is cometric in the standard Krawtchouk order
(Martin–Tanaka, *Commutative association schemes*, §4). -/
theorem isCometric_hamming [Nontrivial α] :
    IsCometric (hammingRel (ι := ι) (α := α)) hammingIdempotent := by
  have h := isAssocScheme_hammingRel (ι := ι) (α := α)
  have hE := isPrimitiveIdempotents_hammingIdempotent (ι := ι) (α := α)
  have hPQ : eigenmatrix (hammingRel (ι := ι) (α := α)) hammingIdempotent =
      dualEigenmatrix (hammingRel (ι := ι) (α := α)) hammingIdempotent := by
    ext i j
    rw [eigenmatrix_hammingRel, dualEigenmatrix_hammingRel]
  have hq (i j k : Fin (Fintype.card ι + 1)) :
      kreinParam (hammingRel (α := α)) hammingIdempotent i j k =
        intersectionNumber (hammingRel (α := α)) i j k := by
    have hp := fun l ↦ eigenmatrix_apply_mul_eigenmatrix_apply h hE l i j
    simp only [hPQ] at hp
    rw [kreinParam_def, div_eq_iff (mul_ne_zero h.natCast_card_ne_zero (hE.trace_ne_zero k))]
    simp_rw [mul_assoc (valency _ _) (dualEigenmatrix _ _ _ i) (dualEigenmatrix _ _ _ j),
      hp, Finset.mul_sum, Finset.sum_mul]
    rw [sum_comm]
    simp_rw [← mul_assoc, mul_comm (valency _ _) (intersectionNumber _ _ _ _),
      mul_assoc (intersectionNumber _ _ _ _), ← Finset.mul_sum,
      sum_valency_mul_dualEigenmatrix_apply_mul_dualEigenmatrix_apply h hE]
    simp
  unfold IsCometric
  simp_rw [hq]
  constructor
  · intro j k hjk
    obtain ⟨x, y, rfl⟩ := h.exists_rel_eq k
    by_contra hn
    obtain ⟨z, hx, hy⟩ := h.intersectionNumber_ne_zero_iff.mp hn
    have ht := hammingDist_triangle x z y
    rw [← hammingRel_val, ← hammingRel_val, ← hammingRel_val, hx, hy,
      Fin.val_one_of_two_le (by have := (hammingRel x y).isLt; omega)] at ht
    omega
  · intro j k hjk
    obtain ⟨x, y, rfl⟩ := h.exists_rel_eq k
    have hxy : x ≠ y := fun he ↦ by simp [he] at hjk
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hxy
    refine h.intersectionNumber_ne_zero_iff.mpr ⟨Function.update x a (y a), ?_, ?_⟩
    · rw [hammingRel_eq_iff, hammingDist_update_eq_one x a ha,
        Fin.val_one_of_two_le (by have := (hammingRel x y).isLt; omega)]
    · rw [hammingRel_eq_iff]
      rw [hammingRel_val] at hjk
      exact Nat.add_right_cancel ((hammingDist_update_add_one ha).trans hjk)

end TauCeti
