/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Hamming.Ball
import TauCeti.Combinatorics.AssociationScheme.DegreeBound
import TauCeti.Combinatorics.AssociationScheme.Hamming.Cometric

/-!
# The absolute bound for codes with few distances

A code of length `n` over an alphabet with `q` letters whose distinct words are at no more than `s`
different Hamming distances has at most `V_q(n, s) = ∑_(j ≤ s) C(n, j) (q - 1)^j` words, the volume
of a Hamming ball of radius `s`. This is the absolute bound for cometric schemes
(`TauCeti.card_le_sum_trace_of_forall_rel_mem`) in the Hamming scheme, where the multiplicity of the
`j`th primitive idempotent is `C(n, j) (q - 1)^j`.

The bound is attained for `n = 3`, `q = 2`, `s = 1` by the code of the four words of even weight,
which are pairwise at distance `2`.

## Main results

* `TauCeti.card_le_hammingBallVolume_of_forall_hammingDist_mem`: a code with at most `s` distances
  between distinct words has at most `V_q(n, s)` words.

## References

* P. Delsarte, *An algebraic approach to the association schemes of coding theory*, Philips Res.
  Rep. Suppl. 10 (1973), Chapters 4 and 5.
-/

public section

open Finset

namespace TauCeti

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

/-- **The absolute bound for codes.** If the Hamming distances between distinct words of a code
`Y` of words `ι → α` lie in a set `A` of at most `s` numbers, then `Y` has at most
`V_q(n, s) = ∑_(j ≤ s) C(n, j) (q - 1)^j` words, where `n = |ι|` and `q = |α|`. -/
theorem card_le_hammingBallVolume_of_forall_hammingDist_mem {s : ℕ} {Y : Finset (ι → α)}
    {A : Finset ℕ} (hA : #A ≤ s) (hYA : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → hammingDist x y ∈ A) :
    #Y ≤ (Fintype.card α).hammingBallVolume (Fintype.card ι) s := by
  classical
  rcases subsingleton_or_nontrivial α with hα | hα
  · -- there is at most one word, and the volume is `1`
    refine (card_le_one.2 fun x _ y _ ↦ Subsingleton.elim x y).trans ?_
    obtain hq | hq :=
      Nat.le_one_iff_eq_zero_or_eq_one.1 (Fintype.card_le_one_iff_subsingleton.2 hα) <;>
    simp [hq]
  have hle := card_le_sum_trace_of_forall_rel_mem (isAssocScheme_hammingRel (ι := ι) (α := α))
    isPrimitiveIdempotents_hammingIdempotent isCometric_hamming (Y := Y) (s := s)
    (S := univ.filter fun i ↦ (i : ℕ) ∈ A)
    ((card_le_card_of_injOn _ (fun i hi ↦ (mem_filter.1 hi).2) Fin.val_injective.injOn).trans hA)
    fun x hx y hy hxy ↦ mem_filter.2 ⟨mem_univ _, by
      rw [hammingRel_val]
      exact hYA x hx y hy hxy⟩
  rw [sum_filter_trace_hammingIdempotent] at hle
  exact_mod_cast hle

/-- The four binary words of length `3` and even weight are pairwise at distance `2`, and attain the
absolute bound `V_2(3, 1) = C(3, 0) + C(3, 1) = 4` for one distance. -/
example :
    let Y : Finset (Fin 3 → Fin 2) := {x | x 0 + x 1 + x 2 = 0}
    (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → hammingDist x y ∈ ({2} : Finset ℕ)) ∧
      #Y = (Fintype.card (Fin 2)).hammingBallVolume (Fintype.card (Fin 3)) 1 := by
  rw [Nat.hammingBallVolume_def]
  decide

end TauCeti
