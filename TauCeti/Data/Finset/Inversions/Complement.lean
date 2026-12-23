/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finset.Inversions

/-!
# Inversions of the complement and of the reversal of a word

The complement of a word `w : Fin n → β` is the word `OrderDual.toDual ∘ w` with the same letters,
compared in the reversed order, and its reversal is the word `w ∘ Fin.rev`. When the letters of `w`
are distinct, each of the two has as inversions the pairs of positions that `w` keeps in order, up
to the reversal of the positions in the second case. So each of them has
`n.choose 2 - #(Finset.univ.inversions w)` inversions. Doing both operations preserves the number
of inversions of every word, with or without repeated letters.

## Main results

* `Finset.card_inversions_comp_strictAnti_add_card_inversions`: for an injective `f` and a strictly
  decreasing `g`, the numbers of inversions of `g ∘ f` and of `f` on `s` add up to the number of
  pairs of elements of `s`.
* `Finset.card_univ_inversions_comp_comp_rev`: reading a word backwards, with the order of the
  letters reversed, preserves the number of inversions.
* `Finset.card_univ_inversions_comp_rev_add_card_univ_inversions`: the numbers of inversions of a
  word of length `n` with distinct letters and of its reversal add up to `n.choose 2`.
* `Finset.card_univ_inversions_toDual_comp`, `Finset.card_univ_inversions_comp_rev`: the numbers of
  inversions of the complement and of the reversal of a word with distinct letters.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.3.
-/

public section

open Function

namespace Finset

variable {α β γ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ]

/-- Postcomposing an injective map `f` with a strictly decreasing map `g` exchanges inversions and
noninversions, so the numbers of inversions of `g ∘ f` and of `f` on `s` add up to the number
`(#s).choose 2` of pairs `a < b` of elements of `s`. -/
theorem card_inversions_comp_strictAnti_add_card_inversions {f : α → β} (hf : Injective f)
    {g : β → γ} (hg : StrictAnti g) (s : Finset α) :
    #(s.inversions (g ∘ f)) + #(s.inversions f) = (#s).choose 2 := by
  rw [inversions_comp_strictAnti hf hg, card_sdiff_add_card_eq_card
    (inversions_subset_filter_lt s f), card_product_filter_lt]

variable {n : ℕ}

/-- **Reading a word backwards, with the order of the letters reversed, preserves the number of
inversions.** The order of the letters is reversed by a strictly decreasing map `g`, for instance
`OrderDual.toDual`, and the letters of the word may repeat. -/
theorem card_univ_inversions_comp_comp_rev {g : β → γ} (hg : StrictAnti g) (w : Fin n → β) :
    #(univ.inversions (g ∘ w ∘ Fin.rev)) = #(univ.inversions w) :=
  card_equiv ((Equiv.prodComm _ _).trans (Fin.revPerm.prodCongr Fin.revPerm)) fun p ↦ by
    simp [hg.lt_iff_gt]

/-- The **complement** of a word `w` of length `n` with distinct letters, that is, the word `w`
compared in the reversed order of the letters, has `n.choose 2 - inv(w)` inversions, where `inv(w)`
is the number of inversions of `w`. -/
theorem card_univ_inversions_toDual_comp {w : Fin n → β} (hw : Injective w) :
    #(univ.inversions (OrderDual.toDual ∘ w)) = n.choose 2 - #(univ.inversions w) := by
  have h := card_inversions_comp_strictAnti_add_card_inversions hw
    (g := OrderDual.toDual) strictMono_id.dual_right univ
  rw [card_fin] at h
  exact Nat.eq_sub_of_add_eq h

/-- The numbers of inversions of a word of length `n` with distinct letters and of its reversal
`w ∘ Fin.rev` add up to `n.choose 2`. -/
theorem card_univ_inversions_comp_rev_add_card_univ_inversions {w : Fin n → β} (hw : Injective w) :
    #(univ.inversions (w ∘ Fin.rev)) + #(univ.inversions w) = n.choose 2 := by
  have hg : StrictAnti (OrderDual.toDual : β → βᵒᵈ) := strictMono_id.dual_right
  have h := card_inversions_comp_strictAnti_add_card_inversions (hw.comp Fin.rev_injective) hg univ
  rwa [card_univ_inversions_comp_comp_rev hg, card_fin, add_comm] at h

/-- The **reversal** of a word `w` of length `n` with distinct letters has `n.choose 2 - inv(w)`
inversions, where `inv(w)` is the number of inversions of `w`. -/
theorem card_univ_inversions_comp_rev {w : Fin n → β} (hw : Injective w) :
    #(univ.inversions (w ∘ Fin.rev)) = n.choose 2 - #(univ.inversions w) :=
  Nat.eq_sub_of_add_eq (card_univ_inversions_comp_rev_add_card_univ_inversions hw)

end Finset
