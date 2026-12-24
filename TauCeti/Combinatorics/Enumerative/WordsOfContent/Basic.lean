/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Multinomial
import TauCeti.Data.Fintype.Fiber
import TauCeti.Data.Nat.Choose.Multinomial

/-!
# Words with given letters

The content of a word `w : Fin n → α` is the multiset `Finset.univ.val.map w` of its letters. For a
multiset `M`, the words of length `n` and content `M` are the arrangements of the elements of `M` in
a row. They form a finite set, `TauCeti.wordsOfContent n M`, which is empty unless `M` has `n`
elements.

The words with the content of a given word `s` are its rearrangements `s ∘ σ`, for permutations `σ`
of the positions, and each of them comes from `∏ a, (M.count a)!` permutations. This converts sums
over the symmetric group into sums over words (`TauCeti.sum_perm_comp_eq_smul_sum_wordsOfContent`).

## Main definitions

* `TauCeti.wordsOfContent n M`: the finite set of words of length `n` whose multiset of letters is
  `M`.

## Main results

* `TauCeti.card_wordsOfContent`: a multiset `M` with `n` elements is the content of
  `M.countPerms` words of length `n`, the multinomial coefficient of its multiplicities.
* `TauCeti.sum_perm_comp_eq_smul_sum_wordsOfContent`: the sum of `f (s ∘ σ)` over the permutations
  `σ` is `∏ a, (M.count a)!` times the sum of `f` over the words with the content `M` of `s`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.2, equation (1.22), and
  §1.7 (permutations of a multiset).
-/

public section

open Finset

namespace TauCeti

variable {α : Type*} [DecidableEq α] {n : ℕ} {M : Multiset α}

/-- The **words of length `n` with content `M`**: the `w : Fin n → α` whose multiset of letters is
`M`. There are none unless `M` has `n` elements. -/
def wordsOfContent (n : ℕ) (M : Multiset α) : Finset (Fin n → α) :=
  {w ∈ Fintype.piFinset fun _ ↦ M.toFinset | univ.val.map w = M}

/-- A word has content `M` exactly when `M` is the multiset of its letters. -/
@[simp]
theorem mem_wordsOfContent {w : Fin n → α} : w ∈ wordsOfContent n M ↔ univ.val.map w = M := by
  rw [wordsOfContent, mem_filter, and_iff_right_iff_imp]
  rintro rfl
  simp

/-- The length of a word is the size of its content. -/
theorem card_eq_of_mem_wordsOfContent {w : Fin n → α} (hw : w ∈ wordsOfContent n M) :
    M.card = n := by
  simp [← mem_wordsOfContent.1 hw]

/-- There are words of length `n` and content `M` exactly when `M` has `n` elements. -/
@[simp]
theorem wordsOfContent_nonempty_iff : (wordsOfContent n M).Nonempty ↔ M.card = n := by
  refine ⟨fun ⟨w, hw⟩ ↦ card_eq_of_mem_wordsOfContent hw, fun h ↦ ?_⟩
  obtain ⟨w, hw⟩ := Multiset.exists_map_univ_eq (X := Fin n) M (by simpa using h)
  exact ⟨w, mem_wordsOfContent.2 hw⟩

/-- Permuting the positions does not change the content of a word. -/
theorem comp_perm_mem_wordsOfContent {w : Fin n → α} (σ : Equiv.Perm (Fin n)) :
    w ∘ σ ∈ wordsOfContent n M ↔ w ∈ wordsOfContent n M := by
  rw [mem_wordsOfContent, mem_wordsOfContent, ← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- The words of length `n` with a given content of size `n` are counted by the multinomial
coefficient of the multiplicities of the letters. -/
theorem card_wordsOfContent (hM : M.card = n) : #(wordsOfContent n M) = M.countPerms := by
  rw [← Nat.card_subtype_map_univ_eq_countPerms (X := Fin n) (by simpa using hM),
    Nat.subtype_card _ fun _ ↦ mem_wordsOfContent]

/-- **From permutations to words**: if the word `s` has content `M`, then the sum of `f (s ∘ σ)`
over the permutations `σ` of the positions is `∏ a, (M.count a)!` times the sum of `f` over the
words of content `M`, since each of these words is `s ∘ σ` for that many permutations `σ`. -/
theorem sum_perm_comp_eq_smul_sum_wordsOfContent {A : Type*} [AddCommMonoid A] {s : Fin n → α}
    (hs : s ∈ wordsOfContent n M) (f : (Fin n → α) → A) :
    ∑ σ : Equiv.Perm (Fin n), f (s ∘ σ) =
      (∏ a ∈ M.toFinset, (M.count a).factorial) • ∑ w ∈ wordsOfContent n M, f w := by
  rw [← sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin n) ↦ s ∘ σ)
    (fun σ _ ↦ (comp_perm_mem_wordsOfContent σ).2 hs), ← sum_nsmul]
  refine sum_congr rfl fun w hw ↦ ?_
  rw [sum_congr rfl fun σ hσ ↦ congrArg f (mem_filter.1 hσ).2, sum_const,
    ← Nat.card_subtype_equiv_of_map_univ_eq (mem_wordsOfContent.1 hw) (mem_wordsOfContent.1 hs),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [funext_iff, Function.comp_apply]

end TauCeti
