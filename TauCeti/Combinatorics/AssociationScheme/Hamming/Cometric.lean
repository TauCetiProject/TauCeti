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

The two eigenmatrices of the Hamming scheme coincide, so its Krein parameters are its intersection
numbers. The number `p^k_1j` counts the words at distance `1` from `x` and `j` from `y`, for `x` and
`y` at distance `k`. By the triangle inequality there is none when `k > j + 1`, and changing one
letter of `x` to that of `y` gives one when `k = j + 1`.

## Main results

* `TauCeti.kreinParam_hammingRel`: the Krein parameters of the Hamming scheme are its intersection
  numbers.
* `TauCeti.isCometric_hamming`: the Hamming scheme over an alphabet with at least two letters is
  cometric for the standard order of its idempotents.

## References

* W. J. Martin and H. Tanaka, *Commutative association schemes*, European J. Combin. 30 (2009),
  1497–1525, §4.
* C. Godsil, *Association Schemes*, lecture notes, University of Waterloo, 2010, §2.4.
-/

public section

namespace TauCeti

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nontrivial α]

/-- The Krein parameters of the Hamming scheme are its intersection numbers. -/
theorem kreinParam_hammingRel (i j k : Fin (Fintype.card ι + 1)) :
    kreinParam (hammingRel (ι := ι) (α := α)) hammingIdempotent i j k =
      intersectionNumber (hammingRel (ι := ι) (α := α)) i j k :=
  kreinParam_eq_intersectionNumber isAssocScheme_hammingRel isPrimitiveIdempotents_hammingIdempotent
    (by ext i j; rw [eigenmatrix_hammingRel, dualEigenmatrix_hammingRel]) i j k

/-- **The Hamming scheme is cometric** for the order `TauCeti.hammingIdempotent` of its primitive
idempotents, over an alphabet with at least two letters. -/
theorem isCometric_hamming :
    IsCometric (hammingRel (ι := ι) (α := α)) hammingIdempotent := by
  have h := isAssocScheme_hammingRel (ι := ι) (α := α)
  simp_rw [isCometric_iff, kreinParam_hammingRel]
  refine ⟨fun j k hjk ↦ ?_, fun j k hjk ↦ ?_⟩
  · obtain ⟨x, y, rfl⟩ := h.exists_rel_eq k
    by_contra hn
    obtain ⟨z, hx, hy⟩ := h.intersectionNumber_ne_zero_iff.mp hn
    have ht := hammingDist_triangle x z y
    rw [← hammingRel_val, ← hammingRel_val, ← hammingRel_val, hx, hy,
      Fin.val_one_of_two_le (by have := (hammingRel x y).isLt; omega)] at ht
    omega
  · obtain ⟨x, y, rfl⟩ := h.exists_rel_eq k
    have hxy : x ≠ y := fun he ↦ by simp [he] at hjk
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hxy
    refine h.intersectionNumber_ne_zero_iff.mpr ⟨Function.update x a (y a), ?_, ?_⟩
    · rw [hammingRel_eq_iff, hammingDist_update_eq_one x a ha,
        Fin.val_one_of_two_le (by have := (hammingRel x y).isLt; omega)]
    · rw [hammingRel_eq_iff]
      rw [hammingRel_val] at hjk
      exact Nat.add_right_cancel ((hammingDist_update_add_one ha).trans hjk)

end TauCeti
