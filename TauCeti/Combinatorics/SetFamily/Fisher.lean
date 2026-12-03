/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.LinearAlgebra.Matrix.Gram.ConstantOffDiagonal

/-!
# Fisher’s inequality

`Finset.card_le_of_isIntersectingOf_singleton` bounds a family with constant
pairwise intersection size by the size of its ground type, provided every member is nonempty.

## References

* L. Babai and P. Frankl, *Linear Algebra Methods in Combinatorics*, §1.3.
-/

public section

namespace Finset

/-- The dot product of two finset indicator vectors is the cardinality of their intersection. -/
theorem dotProduct_indicator_eq_card_inter {α R : Type*} [Fintype α] [DecidableEq α]
    [NonAssocSemiring R] (A B : Finset α) :
    (fun a : α ↦ if a ∈ A then (1 : R) else 0) ⬝ᵥ
      (fun a ↦ if a ∈ B then (1 : R) else 0) = #(A ∩ B) := by
  calc
    _ = ∑ a : α, if a ∈ A ∩ B then (1 : R) else 0 := by
      unfold dotProduct
      refine sum_congr rfl fun a _ ↦ ?_
      by_cases hA : a ∈ A <;> by_cases hB : a ∈ B <;> simp [mem_inter, hA, hB]
    _ = _ := by
      simpa only [filter_mem_eq_inter, univ_inter] using
        (sum_boole (R := R) (· ∈ A ∩ B) univ)

/-- **Nonuniform Fisher’s inequality.** If the members of `F` are nonempty and every
two distinct members intersect in exactly `t` elements, then `#F` is at most the
cardinality of the ground type. -/
theorem card_le_of_isIntersectingOf_singleton {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset (Finset α)) {t : ℕ} (hne : ∅ ∉ F)
    (hinter : Set.IsIntersectingOf {t} (F : Set (Finset α))) :
    #F ≤ Fintype.card α := by
  have hinter_eq {A B : Finset α} (hA : A ∈ F) (hB : B ∈ F) (hAB : A ≠ B) :
      #(A ∩ B) = t := Set.mem_singleton_iff.mp (hinter hA hB hAB)
  have hpos (A : F) : 0 < #A.val :=
    card_pos.mpr (ne_empty_iff_nonempty.mp fun h ↦ hne (h ▸ A.property))
  by_cases hsmall : ∃ A ∈ F, #A < t
  · obtain ⟨A, hA, ht⟩ := hsmall
    have hF : F ⊆ {A} := fun B hB ↦ mem_singleton.mpr (by
      by_contra hBA
      exact ht.not_ge ((hinter_eq hB hA hBA) ▸ card_le_card inter_subset_right))
    have hle : #F ≤ 1 := (card_le_card hF).trans_eq (card_singleton A)
    exact hle.trans ((Nat.succ_le_of_lt (hpos ⟨A, hA⟩)).trans (card_le_univ A))
  have hge (A : F) : t ≤ #A.val := Nat.le_of_not_gt fun h ↦ hsmall ⟨A, A.property, h⟩
  -- The rational incidence vectors have Gram entries given by intersection sizes.
  let v (A : F) (a : α) : ℚ := if a ∈ A.val then 1 else 0
  let d (A : F) : ℚ := (#A.val : ℚ) - t
  have hdiagGram (A : F) : v A ⬝ᵥ v A = d A + t := by
    simp only [v, dotProduct_indicator_eq_card_inter, inter_self, d, sub_add_cancel]
  have hoffGram (A B : F) (hAB : A ≠ B) : v A ⬝ᵥ v B = t := by
    simp only [v, dotProduct_indicator_eq_card_inter,
      hinter_eq A.property B.property (Subtype.val_injective.ne hAB)]
  have hd (A : F) : 0 ≤ d A := sub_nonneg.mpr (by exact_mod_cast hge A)
  have hdiag (A : F) : 0 < d A + (t : ℚ) := by
    simpa only [d, sub_add_cancel, Nat.cast_pos] using hpos A
  have hsep : Pairwise fun A B : F ↦ 0 < d A + d B := by
    intro A B hAB
    by_cases hA : t < #A.val
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr (by exact_mod_cast hA)) (hd B)
    have htA : #A.val = t := le_antisymm (Nat.le_of_not_gt hA) (hge A)
    have hi := hinter_eq A.property B.property (Subtype.val_injective.ne hAB)
    have hsub : A.val ⊆ B.val :=
      inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (htA.trans hi.symm).le)
    have hB : t < #B.val := htA ▸ card_lt_card (ssubset_of_subset_of_ne hsub
      (Subtype.val_injective.ne hAB))
    exact add_pos_of_nonneg_of_pos (hd A) (sub_pos.mpr (by exact_mod_cast hB))
  have hv : LinearIndependent ℚ v :=
    linearIndependent_of_dotProduct_eq_ite_add hdiagGram hoffGram hd (Nat.cast_nonneg _) hdiag hsep
  simpa only [Fintype.card_coe, Module.finrank_fintype_fun_eq_card] using
    hv.fintype_card_le_finrank

end Finset
