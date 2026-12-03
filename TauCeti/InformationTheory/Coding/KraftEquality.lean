/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Finset.Preimage
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Stream.Init

/-!
# Kraft's equality for complete prefix codes

Let `P` be a finite set of words over an alphabet `ι` such that every infinite sequence
`ω : ℕ → ι` has exactly one prefix in `P`, that is, exactly one word `w ∈ P` with
`List.ofFn (fun k : Fin w.length ↦ ω k) = w`: a complete prefix code. If weights `p i` in a
semiring sum to `1`, then the weights `p i₁ * ⋯ * p iₙ` of the words `[i₁, …, iₙ]` of
`P` also sum to `1` (`TauCeti.sum_prod_map_eq_one_of_existsUnique_prefix`).

With the weights `p i = 1 / #ι` this is the case of equality in Kraft's inequality for prefix-free
codes, `InformationTheory.IsPrefixFree.finsetSum_one_div_card_pow_length_le_one`. With the weights
`p i = r i ^ s`, where `r i` are the ratios of an iterated function system and `s` its similarity
dimension, it says that `∑ r_w ^ s = 1` over every such set of words `w`, the identity behind
the covering and measure estimates for self-similar sets.

The proof is by induction on the length of the longest word of `P`. A code containing the empty
word is `{[]}`. Otherwise, for each letter `i`, the words of `P` beginning with `i`, with that
letter removed, form a complete prefix code with shorter words, and a sum over `P` splits along
these codes (`TauCeti.sum_eq_sum_sum_preimage_cons`).

## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, Lemma 2.2.4(i).
-/

public section

open Finset

namespace TauCeti

variable {ι R : Type*}

/-- The word `j :: w` is a prefix of the sequence `i, ω 0, ω 1, …` exactly when `j = i` and `w` is a
prefix of `ω`. -/
private theorem ofFn_cons_eq_cons_iff (i j : ι) (w : List ι) (ω : ℕ → ι) :
    List.ofFn (fun k : Fin (j :: w).length ↦ Stream'.cons i ω k) = j :: w ↔
      i = j ∧ List.ofFn (fun k : Fin w.length ↦ ω k) = w := by
  simp [List.ofFn_succ, Stream'.cons]

/-- In a finite set of words in which every sequence has exactly one prefix, a code containing the
empty word is `{[]}`: every word is a prefix of some sequence, which also has the prefix `[]`. -/
private theorem eq_singleton_nil_of_existsUnique_prefix [Nonempty ι] {P : Finset (List ι)}
    (hP : ∀ ω : ℕ → ι, ∃! w, w ∈ P ∧ List.ofFn (fun k : Fin w.length ↦ ω k) = w)
    (hnil : [] ∈ P) : P = {[]} := by
  refine eq_singleton_iff_unique_mem.2 ⟨hnil, fun w hw ↦ ?_⟩
  exact (hP fun k ↦ w.getD k (Classical.arbitrary ι)).unique ⟨hw, by simp⟩ ⟨hnil, by simp⟩

/-- A sum over a finite set of nonempty words splits according to the first letter of the words:
the words beginning with `i` are the words `i :: v` with `v` in the preimage of the set under
`List.cons i`. -/
theorem sum_eq_sum_sum_preimage_cons {M : Type*} [Fintype ι] [AddCommMonoid M]
    {P : Finset (List ι)} (hnil : [] ∉ P) (g : List ι → M) :
    ∑ w ∈ P, g w = ∑ i, ∑ v ∈ P.preimage (List.cons i) List.cons_injective.injOn, g (i :: v) := by
  rw [← sum_sigma univ _ fun x : (_ : ι) × List ι ↦ g (x.1 :: x.2)]
  refine (sum_bij (fun x _ ↦ x.1 :: x.2) (fun x hx ↦ by simpa using hx) (fun x _ y _ h ↦ ?_)
    (fun w hw ↦ ?_) fun _ _ ↦ rfl).symm
  · simpa [Sigma.ext_iff] using h
  · obtain ⟨i, v, rfl⟩ := List.exists_cons_of_ne_nil (ne_of_mem_of_not_mem hw hnil)
    exact ⟨⟨i, v⟩, by simpa using hw, rfl⟩

/-- **Kraft's equality.** Let `P` be a finite set of words such that every sequence `ω : ℕ → ι` has
exactly one prefix in `P`. If the weights `p i` sum to `1`, then the products of the weights along
the words of `P` sum to `1`. -/
theorem sum_prod_map_eq_one_of_existsUnique_prefix [Fintype ι] [Semiring R] {p : ι → R}
    (hp : ∑ i, p i = 1) {P : Finset (List ι)}
    (hP : ∀ ω : ℕ → ι, ∃! w, w ∈ P ∧ List.ofFn (fun k : Fin w.length ↦ ω k) = w) :
    ∑ w ∈ P, (w.map p).prod = 1 := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    have : Subsingleton R := subsingleton_of_zero_eq_one (by simpa using hp)
    exact Subsingleton.elim _ _
  | inr _ =>
  obtain ⟨N, hN⟩ : ∃ N, ∀ w ∈ P, w.length ≤ N := ⟨P.sup List.length, fun w hw ↦ le_sup hw⟩
  induction N generalizing P with
  | zero =>
    -- Every word of `P` is empty, and `P` is nonempty.
    obtain ⟨w, ⟨hw, -⟩, -⟩ := hP fun _ ↦ Classical.arbitrary ι
    rw [eq_singleton_nil_of_existsUnique_prefix hP
      (List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (hN w hw)) ▸ hw)]
    simp
  | succ N ih =>
    by_cases hnil : [] ∈ P
    · simp [eq_singleton_nil_of_existsUnique_prefix hP hnil]
    -- The words of `P` beginning with `i`, with that letter removed, form a complete prefix code.
    have hQ (i : ι) :
        ∑ v ∈ P.preimage (List.cons i) List.cons_injective.injOn, (v.map p).prod = 1 := by
      refine ih (fun ω ↦ ?_) fun v hv ↦ by simpa using hN _ (mem_preimage.1 hv)
      obtain ⟨w, ⟨hw, hwω⟩, hu⟩ := hP (Stream'.cons i ω)
      obtain ⟨j, v, rfl⟩ := List.exists_cons_of_ne_nil (ne_of_mem_of_not_mem hw hnil)
      obtain ⟨rfl, hv⟩ := (ofFn_cons_eq_cons_iff _ _ _ _).1 hwω
      refine ⟨v, ⟨mem_preimage.2 hw, hv⟩, fun v' ⟨hv', hv'ω⟩ ↦ (List.cons_injective (a := i)) ?_⟩
      exact hu _ ⟨mem_preimage.1 hv', (ofFn_cons_eq_cons_iff _ _ _ _).2 ⟨rfl, hv'ω⟩⟩
    rw [sum_eq_sum_sum_preimage_cons hnil]
    simp only [List.map_cons, List.prod_cons, ← mul_sum, hQ, mul_one, hp]

end TauCeti
