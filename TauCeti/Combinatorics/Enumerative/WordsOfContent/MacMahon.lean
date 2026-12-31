/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.Enumerative.Foata.Basic
public import TauCeti.Combinatorics.Enumerative.WordsOfContent.Standardize
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Multinomial
import TauCeti.Data.Fintype.Fiber.Basic
import TauCeti.GroupTheory.Perm.Rearrangement

/-!
# MacMahon's theorems on the words with given letters

Let `M` be a multiset with `n` elements in a linear order, in which the letter `a` occurs `m_a`
times. MacMahon proved that the number of inversions and the major index have the same distribution
on the words with content `M`, given by the Gaussian multinomial coefficient:

`∑_w q ^ inv(w) = ∑_w q ^ maj(w) = [n; m_a, …]_q`.

For the inversions this is the generating function over the rearrangements `s ∘ σ` of a word `s`,
indexed by all permutations `σ` (`TauCeti.sum_pow_card_inversions_comp`), in which every word is
counted `∏ a, m_a!` times. For the major index it follows from Foata's map `Tuple.foata`, which is a
bijection of the words with content `M` and turns the major index into the number of inversions
(`Tuple.card_univ_inversions_foata`).

Sending a word to the inverse of its standardization carries the first sum over to permutations: the
same coefficient counts by inversions the permutations of `Fin n` whose descents are positions where
the increasing list of `M` goes up.

## Main results

* `Tuple.bijOn_foata_wordsOfContent`: Foata's map is a bijection of the words with content `M`.
* `TauCeti.sum_wordsOfContent_pow_card_inversions`,
  `TauCeti.sum_wordsOfContent_pow_maj_descentSet`: the generating functions of the inversions and
  of the major index over the words with content `M` are the Gaussian multinomial coefficient of the
  multiplicities of `M`.
* `TauCeti.sum_descentSet_subset_sortAscents_pow_card_inversions`: the same coefficient is the
  generating function of the inversions over the permutations whose descents are positions where the
  increasing list of `M` goes up.
* `TauCeti.sum_wordsOfContent_replicate_add_replicate_pow_card_inversions`: for `j` letters `a` and
  `k` letters `b` the generating function of the inversions is the Gaussian binomial `[j + k  j]_q`.
* `TauCeti.sum_powersetCard_pow_card_inversions`: the `j`-element subsets `I` of `Fin n`, counted by
  the number of pairs `a < b` with `a ∈ I` and `b ∉ I`, give the Gaussian binomial `[n  j]_q`;
  `TauCeti.natCard_sigma_inversions_fun`: for `q = #κ` this is the number of pairs of such a set and
  a function from its inversions to `κ`.

## References

* P. A. MacMahon, *Two applications of general theorems in combinatory analysis*, Proc. London Math.
  Soc. (2) 15 (1916), 314–321.
* D. Foata, *On the Netto inversion number of a sequence*, Proc. Amer. Math. Soc. 19 (1968),
  236–240.
* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.4, pp. 41–43, and
  Proposition 1.7.1.
-/

public section

open Finset TauCeti

/-! ### Foata's map on the words with given letters -/

namespace Tuple

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- The Foata map rearranges the letters of a word. -/
theorem foata_mem_wordsOfContent {w : Fin n → α} {M : Multiset α} :
    foata w ∈ wordsOfContent n M ↔ w ∈ wordsOfContent n M := by
  simp

/-- **The Foata map is a bijection of the words with given letters.** -/
theorem bijOn_foata_wordsOfContent (n : ℕ) (M : Multiset α) :
    Set.BijOn foata (wordsOfContent n M : Set (Fin n → α)) (wordsOfContent n M) :=
  ((wordsOfContent n M).finite_toSet.injOn_iff_bijOn_of_mapsTo fun _ hw ↦
    mem_coe.2 (foata_mem_wordsOfContent.2 (mem_coe.1 hw))).1 foata_injective.injOn

end Tuple

/-! ### The generating functions -/

namespace TauCeti

variable {α R : Type*} [LinearOrder α] [Semiring R] {n : ℕ} {M : Multiset α}

/-- **MacMahon's theorem on inversions**: over the words with content `M`, the generating function
of the number of inversions is the Gaussian multinomial coefficient of the multiplicities of the
letters in `M`. -/
theorem sum_wordsOfContent_pow_card_inversions (q : R) (hM : M.card = n) :
    ∑ w ∈ wordsOfContent n M, q ^ #(univ.inversions w) = M.toFinsupp.qMultinomial q := by
  -- The identity holds in `ℕ[X]`, where the factorials of the multiplicities cancel, and
  -- specializes to `q`.
  suffices h : ∑ w ∈ wordsOfContent n M, (Polynomial.X : Polynomial ℕ) ^ #(univ.inversions w) =
      M.toFinsupp.qMultinomial Polynomial.X by
    simpa using congrArg (Polynomial.aeval q) h
  obtain ⟨s, rfl⟩ := Multiset.exists_map_univ_eq (X := Fin n) M (by simpa using hM)
  have hcount (a : α) : #{i | s i = a} = (univ.val.map s).toFinsupp a := by
    rw [Multiset.toFinsupp_apply, ← Function.occCount_eq_count_map_univ,
      Function.occCount_eq_card_filter]
  have himage : univ.image s = (univ.val.map s).toFinsupp.support :=
    (Multiset.toFinsupp_support _).symm
  have hperm := sum_perm_comp_eq_smul_sum_wordsOfContent (mem_wordsOfContent.2 (rfl :
    univ.val.map s = _)) fun w ↦ (Polynomial.X : Polynomial ℕ) ^ #(univ.inversions w)
  have hmac := sum_pow_card_inversions_comp (Polynomial.X : Polynomial ℕ) s
  have hbin := prod_gaussianBinomial_eq_qMultinomial (Polynomial.X : Polynomial ℕ) (univ.image s)
    fun a ↦ #{i | s i = a}
  simp only [sum_card_fiberwise_eq_card_filter, mem_filter, mem_image_of_mem s (mem_univ _),
    true_and] at hbin
  rw [hperm, hbin] at hmac
  simp only [hcount, himage, ← Finsupp.qMultinomial_def] at hmac
  simp only [Multiset.toFinsupp_support, Multiset.toFinsupp_apply, nsmul_eq_mul] at hmac
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (prod_ne_zero_iff.2 fun a _ ↦
    Nat.factorial_ne_zero _)) hmac

/-- **MacMahon's theorem on the major index**: over the words with content `M`, the generating
function of the major index is the Gaussian multinomial coefficient of the multiplicities of the
letters in `M`, the same as that of the number of inversions. -/
theorem sum_wordsOfContent_pow_maj_descentSet (q : R) (hM : M.card = n) :
    ∑ w ∈ wordsOfContent n M, q ^ maj (descentSet w) = M.toFinsupp.qMultinomial q := by
  rw [← sum_wordsOfContent_pow_card_inversions q hM]
  have h := Tuple.bijOn_foata_wordsOfContent n M
  exact sum_nbij Tuple.foata h.mapsTo h.injOn h.surjOn fun w _ ↦ by simp

/-- **Inversions of permutations with restricted descents**: over the permutations of `Fin n`
all of whose descents are positions where the increasing list of `M` goes up, the generating
function of the number of inversions is the Gaussian multinomial coefficient of the multiplicities
of the letters in `M`. -/
theorem sum_descentSet_subset_sortAscents_pow_card_inversions (q : R) (hM : M.card = n) :
    ∑ σ ∈ {σ : Equiv.Perm (Fin n) | descentSet σ ⊆ M.sortAscents}, q ^ #(univ.inversions σ) =
      M.toFinsupp.qMultinomial q := by
  rw [← sum_wordsOfContent_pow_card_inversions q hM]
  have h := ((Equiv.inv (Equiv.Perm (Fin n))).bijOn
    (t := ↑({σ | descentSet σ ⊆ M.sortAscents} : Finset (Equiv.Perm (Fin n))))
    fun _ ↦ by simp).comp (bijOn_standardize_wordsOfContent hM)
  -- The inverse of the standardization of `w` has as many inversions as `w`.
  refine (sum_nbij _ h.mapsTo h.injOn h.surjOn fun w _ ↦ ?_).symm
  rw [← Tuple.inversions_standardize w univ]
  simpa using congrArg (q ^ ·) (card_inversions_map_symm (Tuple.standardize w) univ).symm

/-- **Inversions of words in two letters**: over the words with `j` letters `a` and `k` letters `b`,
the generating function of the number of inversions is the Gaussian binomial `[j + k  j]_q`. -/
theorem sum_wordsOfContent_replicate_add_replicate_pow_card_inversions (q : R) {a b : α}
    (hab : a ≠ b) (j k : ℕ) :
    ∑ w ∈ wordsOfContent (j + k) (Multiset.replicate j a + Multiset.replicate k b),
        q ^ #(univ.inversions w) = gaussianBinomial q (j + k) j := by
  rw [sum_wordsOfContent_pow_card_inversions q (by simp),
    Finsupp.qMultinomial_eq_of_support_subset q (s := {a, b}) fun x hx ↦ ?_]
  · rw [← Multiset.qMultinomial_pair]
    simp [hab, hab.symm, Multiset.count_replicate]
  · rw [Multiset.toFinsupp_support, Multiset.mem_toFinset, Multiset.mem_add] at hx
    simpa using hx.imp Multiset.eq_of_mem_replicate Multiset.eq_of_mem_replicate

/-- **Inversions of subsets**: over the `j`-element subsets `I` of `Fin n`, the generating function
of the number of inversions of the word `i ↦ decide (i ∈ I)`, that is, of pairs `a < b` with `a ∈ I`
and `b ∉ I`, is the Gaussian binomial `[n  j]_q`. For `j > n` both sides are zero. -/
theorem sum_powersetCard_pow_card_inversions (q : R) (n j : ℕ) :
    ∑ I ∈ (univ : Finset (Fin n)).powersetCard j, q ^ #(univ.inversions fun i ↦ decide (i ∈ I)) =
      gaussianBinomial q n j := by
  rcases lt_or_ge n j with hj | hj
  · rw [gaussianBinomial_eq_zero_of_lt q hj, powersetCard_eq_empty.2 (by simpa using hj), sum_empty]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [← sum_wordsOfContent_replicate_add_replicate_pow_card_inversions q
    (Ne.symm Bool.false_ne_true) j k]
  refine sum_nbij' (fun I i ↦ decide (i ∈ I)) (fun w ↦ univ.filter (w · = true)) (fun I hI ↦ ?_)
    (fun w hw ↦ ?_) (fun I _ ↦ by simp) (fun w _ ↦ by simp) fun _ _ ↦ rfl
  · have hI := (mem_powersetCard.1 hI).2
    have hnot : #{i | i ∉ I} = k := by
      rw [filter_notMem_eq_sdiff, card_univ_sdiff, Fintype.card_fin, hI, Nat.add_sub_cancel_left]
    refine mem_wordsOfContent.2 (Multiset.ext.2 fun b ↦ ?_)
    rw [← Function.occCount_eq_count_map_univ, Function.occCount_eq_card_filter]
    cases b <;> simp [Multiset.count_replicate, hI, hnot]
  · refine mem_powersetCard.2 ⟨subset_univ _, ?_⟩
    rw [← Function.occCount_eq_card_filter, Function.occCount_eq_count_map_univ,
      mem_wordsOfContent.1 hw]
    simp [Multiset.count_replicate]

/-- The pairs `(I, x)` of a `j`-element subset `I` of `Fin n` and a function `x` from the inversions
of `I` to a finite type `κ` with `q` elements are counted by the Gaussian binomial `[n, j]_q`. -/
theorem natCard_sigma_inversions_fun (n j : ℕ) (κ : Type*) [Finite κ] :
    Nat.card ((I : {I : Finset (Fin n) // #I = j}) ×
        ((univ.inversions fun i ↦ decide (i ∈ I.val)) → κ)) =
      gaussianBinomial (Nat.card κ) n j := by
  simp only [Nat.card_sigma, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [← sum_powersetCard_pow_card_inversions]
  exact (sum_subtype (univ.powersetCard j) (by simp [mem_powersetCard]) fun I ↦
    Nat.card κ ^ #(univ.inversions fun i ↦ decide (i ∈ I))).symm

end TauCeti
