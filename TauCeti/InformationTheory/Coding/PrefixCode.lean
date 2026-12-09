/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.Coding.Kraft
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators

/-!
# Prefix codes with prescribed lengths

A prefix code assigns distinct words over an alphabet to source symbols, with no codeword a
prefix of a different codeword. The empty word is allowed. The finite converse of Kraft's
inequality, `TauCeti.exists_isPrefixCode_length_eq`, realizes any assignment of lengths to
source symbols whose Kraft sum is at most one. Together with Kraft's inequality (using
`InformationTheory.IsPrefixFree.finsetSum_one_div_card_pow_length_le_one`) it gives a numerical
criterion for the feasible lengths in finite source coding.

The proof inducts by removing a symbol of maximal length. After coding the remaining symbols,
count the words of the removed length that extend an existing codeword. The remaining Kraft sum
is strictly less than one, so at least one word is available.

## References

* R. G. Gallager, *Principles of Digital Communication I*, §2.3.3, Theorem 2.3.1 (binary case).
-/

public section

open Finset InformationTheory

namespace TauCeti

variable {ι α : Type*}

/-- A prefix code is an injective assignment of words with prefix-free range. -/
structure IsPrefixCode (c : ι → List α) : Prop where
  /-- Different source symbols have different codewords. -/
  injective : Function.Injective c
  /-- Distinct words in the range of the code are incomparable under the prefix relation. -/
  isPrefixFree : IsPrefixFree (Set.range c)

/-- A family of words is a prefix code exactly when a prefix relation between two assigned
words forces their source symbols to agree. -/
theorem isPrefixCode_iff {c : ι → List α} :
    IsPrefixCode c ↔ ∀ ⦃i j⦄, c i <+: c j → i = j := by
  constructor
  · intro hc i j hij
    exact hc.injective (hc.isPrefixFree _ (Set.mem_range_self i) _ (Set.mem_range_self j) hij)
  · intro h
    refine ⟨fun i j hij ↦ h (by simp only [hij, List.prefix_rfl]), ?_⟩
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact congrArg c (h hij)

/-- Kraft's inequality for the lengths indexed by the source symbols of a finite prefix code. -/
theorem IsPrefixCode.sum_one_div_card_pow_length_le_one [Fintype ι] [Fintype α]
    {c : ι → List α} (hc : IsPrefixCode c) :
    ∑ i, (1 / (Fintype.card α : ℝ)) ^ (c i).length ≤ 1 := by
  classical
  cases isEmpty_or_nonempty α with
  | inl hα =>
    have hw (i : ι) : c i = [] := by
      cases c i with
      | nil => rfl
      | cons a _ => exact isEmptyElim a
    have : Subsingleton ι := ⟨fun i j ↦ hc.injective ((hw i).trans (hw j).symm)⟩
    have hcard := Fintype.card_le_one_iff_subsingleton.mpr ‹Subsingleton ι›
    simpa [hw] using (Nat.cast_le (α := ℝ)).mpr hcard
  | inr hα =>
    have hrange : ((univ.image c : Finset (List α)) : Set (List α)) = Set.range c := by simp
    have h := (hrange ▸ hc.isPrefixFree).finsetSum_one_div_card_pow_length_le_one
    rwa [sum_image hc.injective.injOn] at h

/-- If the Kraft sum of the assigned words is strictly less than one, for every length `n`
there is a word with no assigned word as a prefix. -/
private theorem exists_word_of_kraft_sum_lt_one [Fintype α] [Nonempty α]
    (s : Finset ι) (c : ι → List α) (n : ℕ)
    (h : ∑ i ∈ s, (1 / (Fintype.card α : ℝ)) ^ (c i).length < 1) :
    ∃ w : List α, w.length = n ∧ ∀ i ∈ s, ¬ c i <+: w := by
  classical
  let D := Fintype.card α
  let short := s.filter (fun i ↦ (c i).length ≤ n)
  let words : Finset (List α) := univ.image (List.Vector.toList (n := n))
  let extensions (i : ι) : Finset (List α) :=
    univ.image fun v : List.Vector α (n - (c i).length) ↦ c i ++ v.toList
  have hwords : words.card = D ^ n := by
    simp [words, D, card_image_of_injective, List.Vector.toList_injective]
  have hsize (i : ι) : (extensions i).card ≤ D ^ (n - (c i).length) := by
    simpa [D] using (card_image_le (s := univ (α := List.Vector α (n - (c i).length)))
      (f := fun v ↦ c i ++ v.toList))
  have hD : (0 : ℝ) < D := by exact_mod_cast Fintype.card_pos (α := α)
  have hshort : ∑ i ∈ short, (1 / (D : ℝ)) ^ (c i).length < 1 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity).trans_lt h
  have hcount : ∑ i ∈ short, D ^ (n - (c i).length) < D ^ n := by
    have hscaled := mul_lt_mul_of_pos_left hshort (pow_pos hD n)
    rw [mul_sum, mul_one] at hscaled
    have hterm (i : ι) (hi : i ∈ short) :
        (D : ℝ) ^ n * (1 / (D : ℝ)) ^ (c i).length = (D : ℝ) ^ (n - (c i).length) := by
      rw [one_div, inv_pow, pow_sub₀ _ hD.ne' (mem_filter.mp hi).2]
    rw [sum_congr rfl hterm] at hscaled
    exact_mod_cast hscaled
  have hlt : (short.biUnion extensions).card < words.card := calc
    _ ≤ ∑ i ∈ short, (extensions i).card := card_biUnion_le
    _ ≤ ∑ i ∈ short, D ^ (n - (c i).length) := sum_le_sum fun i _ ↦ hsize i
    _ < words.card := hwords ▸ hcount
  obtain ⟨w, hw, hnot⟩ := not_subset.mp (mt card_le_card hlt.not_ge)
  obtain ⟨v, -, rfl⟩ := mem_image.mp hw
  refine ⟨v.toList, v.toList_length, fun i hi hpre ↦ hnot (mem_biUnion.mpr ⟨i, ?_, ?_⟩)⟩
  · exact mem_filter.mpr ⟨hi, v.toList_length ▸ hpre.length_le⟩
  obtain ⟨tail, htail⟩ := hpre
  have hlength := congrArg List.length htail
  simp only [List.length_append, List.Vector.toList_length] at hlength
  exact mem_image.mpr ⟨⟨tail, by omega⟩, mem_univ _, htail⟩

private theorem exists_prefix_assignment [Fintype α] [Nonempty α] (s : Finset ι) (ℓ : ι → ℕ)
    (h : ∑ i ∈ s, (1 / (Fintype.card α : ℝ)) ^ ℓ i ≤ 1) :
    ∃ c : ι → List α, (∀ i ∈ s, (c i).length = ℓ i) ∧
      ∀ i ∈ s, ∀ j ∈ s, c i <+: c j → i = j := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨fun _ ↦ [], by simp⟩
    obtain ⟨a, ha, hmax⟩ := s.exists_max_image ℓ hs
    have hD : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos (α := α)
    have hpos : 0 < (1 / (Fintype.card α : ℝ)) ^ ℓ a := pow_pos (one_div_pos.mpr hD) _
    have hrest : ∑ i ∈ s.erase a, (1 / (Fintype.card α : ℝ)) ^ ℓ i < 1 := by
      have hadd := sum_erase_add s (fun i ↦ (1 / (Fintype.card α : ℝ)) ^ ℓ i) ha
      linarith only [h, hpos, hadd]
    obtain ⟨c, hlen, hprefix⟩ := ih (s.erase a) (erase_ssubset ha) hrest.le
    have hlen_le (i : ι) (hi : i ∈ s.erase a) : (c i).length ≤ ℓ a :=
      (hlen i hi).trans_le (hmax i (mem_of_mem_erase hi))
    have hsum : ∑ i ∈ s.erase a, (1 / (Fintype.card α : ℝ)) ^ (c i).length < 1 :=
      (sum_congr rfl fun i hi ↦ by rw [hlen i hi]).trans_lt hrest
    obtain ⟨w, hw, hfresh⟩ := exists_word_of_kraft_sum_lt_one (s.erase a) c (ℓ a) hsum
    refine ⟨Function.update c a w, ?_, ?_⟩
    · intro i hi
      by_cases hia : i = a
      · subst i; simpa using hw
      · simpa [Function.update_of_ne hia] using hlen i (mem_erase.mpr ⟨hia, hi⟩)
    · intro i hi j hj hp
      by_cases hia : i = a
      · subst i
        by_cases hja : j = a
        · exact hja.symm
        have hj' := mem_erase.mpr ⟨hja, hj⟩
        simp only [Function.update_self, Function.update_of_ne hja] at hp
        have heq := hp.eq_of_length_le (hw ▸ hlen_le j hj')
        exact (hfresh j hj' (by simp only [← heq, List.prefix_rfl])).elim
      · have hi' := mem_erase.mpr ⟨hia, hi⟩
        by_cases hja : j = a
        · subst j
          exact (hfresh i hi' (by simpa [Function.update_of_ne hia] using hp)).elim
        · exact hprefix i hi' j (mem_erase.mpr ⟨hja, hj⟩)
            (by simpa [Function.update_of_ne hia, Function.update_of_ne hja] using hp)

/-- **Converse of Kraft's inequality.** Over any nonempty finite alphabet, a finite family of
lengths whose Kraft sum is at most one is realized by a prefix code. -/
theorem exists_isPrefixCode_length_eq [Fintype ι] [Fintype α] [Nonempty α]
    (ℓ : ι → ℕ) (h : ∑ i, (1 / (Fintype.card α : ℝ)) ^ ℓ i ≤ 1) :
    ∃ c : ι → List α, IsPrefixCode c ∧ ∀ i, (c i).length = ℓ i := by
  obtain ⟨c, hlen, hprefix⟩ := exists_prefix_assignment univ ℓ h
  exact ⟨c, isPrefixCode_iff.mpr (fun {i j} ↦ hprefix i (mem_univ i) j (mem_univ j)),
    fun i ↦ hlen i (mem_univ i)⟩

end TauCeti
