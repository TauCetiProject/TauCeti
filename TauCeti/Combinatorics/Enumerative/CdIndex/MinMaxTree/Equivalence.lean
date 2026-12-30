/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.CdIndex.MinMaxTree.Basic
public import TauCeti.Combinatorics.Enumerative.Descent.Alternating
public import TauCeti.Combinatorics.Enumerative.MinMaxTree.Equivalence
public import TauCeti.Combinatorics.Enumerative.Zigzag
import TauCeti.Combinatorics.Enumerative.Descent.Andre
import TauCeti.Combinatorics.Enumerative.MinMaxTree.Descent

/-!
# The descent sets in an M-equivalence class

Let `σ` be a permutation of `Fin n` and let `Φ_σ` be the word in `c` and `d` of its min-max tree
(`BinaryTree.cdWord`). All permutations M-equivalent to `σ` have the same word. This file shows that
their descent sets, with positions counted from `1`, are exactly the sets `S ⊆ {1, …, n - 1}` for
which the word `u_S` in `a` and `b` occurs in the expansion of `Φ_σ` under `c = a + b`,
`d = ab + ba`, and that each of these sets comes from one permutation in the class. Hence
`Φ_σ(a + b, ab + ba)` is the sum of the words `u_{D(τ)}` over the permutations `τ` M-equivalent to
`σ`.

The sets of the odd and of the even numbers in `{1, …, n - 1}` are among these sets for every `σ`.
So every M-equivalence class contains exactly one alternating and exactly one reverse alternating
permutation, and the number of classes is the zigzag number `E_n`.

## Main results

* `Equiv.Perm.image_descentSubset_filter_minMaxEquiv`: the descent sets of the permutations
  M-equivalent to `σ`.
* `Equiv.Perm.existsUnique_minMaxEquiv_and_descentSubset_eq`: each of these sets is the descent set
  of exactly one permutation M-equivalent to `σ`.
* `Equiv.Perm.cdSubst_prod_map_ι_cdWord_minMaxTree`: the image of `Φ_σ` under `c ↦ a + b`,
  `d ↦ ab + ba` is the sum of the words `u_{D(τ)}` over the permutations `τ` M-equivalent to `σ`.
* `Equiv.Perm.existsUnique_minMaxEquiv_and_isAlternating`,
  `Equiv.Perm.existsUnique_minMaxEquiv_and_isReverseAlternating`: each class contains exactly one
  alternating and exactly one reverse alternating permutation.
* `Equiv.Perm.sum_filter_sum_filter_minMaxEquiv_of_existsUnique`: a sum over all permutations is a
  sum over the classes of a system of representatives, such as the alternating permutations.
* `Equiv.Perm.natCard_quotient_minMaxSetoid`: there are `E_n` classes.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.6.3, pp. 58–60.
* G. Hetyei, E. Reiner, *Permutation trees and variation statistics*, European J. Combin. 19 (1998),
  847–866.
* The results follow `minMaxPatterns_eq_of_mem_mClass`, `descentSet_mem_descentClassSets`,
  `exists_mem_mClass_descentSet_eq`, `existsUnique_mem_mClass_descentSet_eq`, `cdSubst_cdWord`,
  `existsUnique_isAlternating_mem_mClass`, `existsUnique_isReverseAlternating_mem_mClass` and
  `card_image_mClass` in `EnumerativeCombinatorics/Permutation/CDIndex/MEquivalence.lean` of
  AxiomMath/EnumerativeCombinatorics by Colin Defant (Apache-2.0), commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa. There a permutation with a given descent set is
  constructed position by position and its uniqueness follows by counting; here the uniqueness is
  proved first and the existence follows by counting. The sum over the classes of a system of
  representatives is a step in the proof of `cdSubst_sum_cdWord` in `BetaDescent.lean`, in the
  same directory.
-/

public section

open Finset FreeAlgebra TauCeti
open List (ofFn)

namespace Equiv.Perm

variable {n : ℕ} {σ τ : Perm (Fin n)} {S : Finset ℕ}

/-- The min-max trees of M-equivalent permutations have the same cd-word. -/
theorem MinMaxEquiv.cdWord_minMaxTree_ofFn_eq (h : σ.MinMaxEquiv τ) :
    (ofFn σ).minMaxTree.cdWord = (ofFn τ).minMaxTree.cdWord := by
  simpa only [BinaryTree.cdWord_map] using
    congrArg BinaryTree.cdWord (h.map_const_minMaxTree_ofFn_eq ())

/-- **The descent sets in an M-equivalence class**: the descent sets of the permutations
M-equivalent to `σ`, with positions counted from `1`, are the sets `S ⊆ {1, …, n - 1}` such that the
letters `d` in the cd-word of the min-max tree of `σ` have their first places in `ω(S)`. -/
theorem image_descentSubset_filter_minMaxEquiv (σ : Perm (Fin n)) :
    ({τ | σ.MinMaxEquiv τ} : Finset (Perm (Fin n))).image
        (fun τ : Perm (Fin n) ↦ descentSubset τ) =
      {S ∈ (Ioo 0 n).powerset | (ofFn σ).minMaxTree.cdWord.dPositions ⊆ n.omegaSet S} := by
  refine eq_of_subset_of_card_le (image_subset_iff.2 fun τ hτ ↦ ?_) ?_
  · rw [mem_filter_univ] at hτ
    rw [mem_filter, mem_powerset, ← Icc_add_one_sub_one_eq_Ioo, zero_add,
      hτ.cdWord_minMaxTree_ofFn_eq]
    exact ⟨descentSubset_subset_Icc _, τ.injective.dPositions_cdWord_minMaxTree_subset_omegaSet⟩
  · rw [List.card_filter_dPositions_subset_omegaSet _ (by simp), List.length_cdWord_minMaxTree,
      card_image_of_injOn (by simpa using σ.injOn_descentSubset_minMaxEquiv),
      card_filter_minMaxEquiv]

/-- A sum over the descent sets of the permutations M-equivalent to `σ` is a sum over the sets
`S ⊆ {1, …, n - 1}` such that the letters `d` in the cd-word of the min-max tree of `σ` have their
first places in `ω(S)`. -/
theorem sum_filter_minMaxEquiv_comp_descentSubset {M : Type*} [AddCommMonoid M] (σ : Perm (Fin n))
    (f : Finset ℕ → M) :
    ∑ τ with σ.MinMaxEquiv τ, f (descentSubset τ) =
      ∑ S ∈ (Ioo 0 n).powerset with (ofFn σ).minMaxTree.cdWord.dPositions ⊆ n.omegaSet S, f S := by
  rw [← image_descentSubset_filter_minMaxEquiv,
    sum_image (by simpa using σ.injOn_descentSubset_minMaxEquiv)]

/-- In a semiring, the cd-word of the min-max tree of `σ` at `c = a + b` and `d = ab + ba` is the
sum of the words in `a` and `b` of the descent sets of the permutations M-equivalent to `σ`. -/
theorem prod_map_add_mul_add_mul_cdWord_minMaxTree (σ : Perm (Fin n)) {A : Type*}
    [Semiring A] (a b : A) :
    ((ofFn σ).minMaxTree.cdWord.map ![a + b, a * b + b * a]).prod =
      ∑ τ with σ.MinMaxEquiv τ, abWord a b n (descentSubset τ) := by
  rw [prod_map_add_mul_add_mul_eq_sum_abWord a b _ (n := n) (by simp),
    sum_filter_minMaxEquiv_comp_descentSubset]

/-- **The cd-word of a permutation expands into its M-equivalence class**: the substitution
`c ↦ a + b`, `d ↦ ab + ba` sends the cd-word of the min-max tree of `σ` to the sum of the words in
`a` and `b` of the descent sets of the permutations M-equivalent to `σ`. -/
theorem cdSubst_prod_map_ι_cdWord_minMaxTree (σ : Perm (Fin n)) (R : Type*) [CommSemiring R] :
    cdSubst R ((ofFn σ).minMaxTree.cdWord.map (ι R)).prod =
      ∑ τ with σ.MinMaxEquiv τ, abWord (ι R 0) (ι R 1) n (descentSubset τ) := by
  rw [cdSubst_prod_map_ι R _ (n := n) (by simp), sum_filter_minMaxEquiv_comp_descentSubset]

/-- If `S ⊆ {1, …, n - 1}` and the letters `d` in the cd-word of the min-max tree of `σ` have their
first places in `ω(S)`, then exactly one permutation M-equivalent to `σ` has the descent set `S`,
with positions counted from `1`. -/
theorem existsUnique_minMaxEquiv_and_descentSubset_eq (σ : Perm (Fin n)) (hS : S ⊆ Ioo 0 n)
    (h : (ofFn σ).minMaxTree.cdWord.dPositions ⊆ n.omegaSet S) :
    ∃! τ : Perm (Fin n), σ.MinMaxEquiv τ ∧ descentSubset τ = S := by
  obtain ⟨τ, hτ, rfl⟩ := mem_image.1 <|
    (Finset.ext_iff.1 σ.image_descentSubset_filter_minMaxEquiv S).2 <|
      mem_filter.2 ⟨mem_powerset.2 hS, h⟩
  rw [mem_filter_univ] at hτ
  exact ⟨τ, ⟨hτ, rfl⟩, fun υ hυ ↦ σ.injOn_descentSubset_minMaxEquiv hυ.1 hτ hυ.2⟩

/-- Every M-equivalence class contains exactly one permutation whose descent set, with positions
counted from `1`, consists of the odd numbers in `{1, …, n - 1}`, and exactly one for the even
numbers: these are the sets `S` for which `ω(S)` is as large as possible. -/
private theorem existsUnique_minMaxEquiv_and_descentSubset_eq_of_eq_or_eq (σ : Perm (Fin n))
    (h : S = {s ∈ Icc 1 (n - 1) | Odd s} ∨ S = {s ∈ Icc 1 (n - 1) | Even s}) :
    ∃! τ : Perm (Fin n), σ.MinMaxEquiv τ ∧ descentSubset τ = S := by
  have hIcc : Icc 1 (n - 1) = Ioo 0 n := Icc_add_one_sub_one_eq_Ioo 0 n
  rw [hIcc] at h
  have hS : S ⊆ Ioo 0 n := by
    obtain rfl | rfl := h <;> exact filter_subset _ _
  refine σ.existsUnique_minMaxEquiv_and_descentSubset_eq hS ?_
  rw [(Nat.omegaSet_eq_Ioo_iff hS).2 h]
  simpa only [List.sum_map_cdWord_minMaxTree, List.length_ofFn] using
    (ofFn σ).minMaxTree.cdWord.dPositions_subset_Ioo

/-- **Every M-equivalence class contains exactly one alternating permutation.** -/
theorem existsUnique_minMaxEquiv_and_isAlternating (σ : Perm (Fin n)) :
    ∃! τ : Perm (Fin n), σ.MinMaxEquiv τ ∧ IsAlternating τ := by
  simpa only [isAlternating_iff_descentSubset_eq] using
    σ.existsUnique_minMaxEquiv_and_descentSubset_eq_of_eq_or_eq (.inl rfl)

/-- **Every M-equivalence class contains exactly one reverse alternating permutation.** -/
theorem existsUnique_minMaxEquiv_and_isReverseAlternating (σ : Perm (Fin n)) :
    ∃! τ : Perm (Fin n), σ.MinMaxEquiv τ ∧ IsReverseAlternating τ := by
  simpa only [isReverseAlternating_iff_descentSubset_eq] using
    σ.existsUnique_minMaxEquiv_and_descentSubset_eq_of_eq_or_eq (.inr rfl)

/-- If every M-equivalence class contains exactly one permutation with the property `p`, then a sum
over all permutations of `Fin n` is a sum over the classes of the permutations with this property.
This applies to the alternating and to the reverse alternating permutations. -/
theorem sum_filter_sum_filter_minMaxEquiv_of_existsUnique {M : Type*} [AddCommMonoid M]
    {p : Perm (Fin n) → Prop} [DecidablePred p]
    (hp : ∀ σ : Perm (Fin n), ∃! τ, σ.MinMaxEquiv τ ∧ p τ) (f : Perm (Fin n) → M) :
    ∑ σ with p σ, ∑ τ with σ.MinMaxEquiv τ, f τ = ∑ τ, f τ := by
  rw [sum_comm' (t' := univ) (s' := fun τ ↦ {σ | τ.MinMaxEquiv σ ∧ p σ})
    fun σ τ ↦ by simpa [and_comm] using fun _ ↦ ⟨.symm, .symm⟩]
  refine sum_congr rfl fun τ _ ↦ ?_
  rw [sum_const, (Fintype.existsUnique_iff_card_one _).1 (hp τ), one_nsmul]

/-- **M-equivalence classes are counted by the zigzag numbers**: there are `E_n` classes of
permutations of `Fin n`. -/
@[simp]
theorem natCard_quotient_minMaxSetoid (n : ℕ) :
    Nat.card (Quotient (minMaxSetoid n)) = zigzag n := by
  rw [← card_filter_isAlternating_eq_zigzag, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine (Nat.card_eq_of_bijective (fun σ ↦ ⟦σ.val⟧) <|
    (Function.bijective_iff_existsUnique _).2 fun q ↦ ?_).symm
  induction q using Quotient.inductionOn with | _ σ
  obtain ⟨τ, ⟨hτ, halt⟩, huniq⟩ := σ.existsUnique_minMaxEquiv_and_isAlternating
  exact ⟨⟨τ, halt⟩, Quotient.sound (minMaxSetoid_apply.2 hτ.symm), fun υ hυ ↦
    Subtype.ext <| huniq υ ⟨(minMaxSetoid_apply.1 (Quotient.exact hυ)).symm, υ.property⟩⟩

end Equiv.Perm
