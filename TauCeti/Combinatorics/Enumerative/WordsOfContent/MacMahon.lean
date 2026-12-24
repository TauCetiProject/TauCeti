/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Foata
public import TauCeti.Combinatorics.Enumerative.WordsOfContent.Basic
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Multinomial
import TauCeti.Data.Fintype.Fiber
import TauCeti.GroupTheory.Perm.Rearrangement

/-!
# MacMahon's theorems on the words with given letters

Let `M` be a multiset with `n` elements in a linear order, in which the letter `a` occurs `m_a`
times. MacMahon proved that the number of inversions and the major index have the same distribution
on the words with content `M`, given by the Gaussian multinomial coefficient:

`∑_w q ^ inv(w) = ∑_w q ^ maj(w) = [n; m_a, …]_q`.

For the inversions this is the generating function over the rearrangements `s ∘ σ` of a word `s`,
indexed by all permutations `σ` (`TauCeti.sum_pow_card_inversions_comp`), in which every word is
counted `∏ a, m_a!` times. For the major index it follows from Foata's map, which is a bijection of
the words with content `M` and turns the major index into the number of inversions.

## Main definitions

* `Tuple.foata w`: the image of the word `w : Fin n → α` under Foata's map, whose list of letters is
  `List.foata (List.ofFn w)`.

## Main results

* `Tuple.bijOn_foata_wordsOfContent`: Foata's map is a bijection of the words with content `M`.
* `Tuple.card_univ_inversions_foata`: `inv(φ(w)) = maj(w)`.
* `TauCeti.sum_wordsOfContent_pow_card_inversions`,
  `TauCeti.sum_wordsOfContent_pow_maj_descentSet`: the generating functions of the inversions and
  of the major index over the words with content `M` are the Gaussian multinomial coefficient of the
  multiplicities of `M`.
* `TauCeti.sum_wordsOfContent_replicate_add_replicate_pow_card_inversions`: for `j` letters `a` and
  `k` letters `b` the generating function of the inversions is the Gaussian binomial `[j + k  j]_q`.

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

/-! ### Foata's map on words of fixed length -/

namespace Tuple

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- The **Foata map** on words `w : Fin n → α`: the word whose list of letters is the image of the
list of letters of `w` under `List.foata`. -/
def foata (w : Fin n → α) : Fin n → α :=
  fun i ↦ (List.ofFn w).foata[i]'(by simp)

/-- The letters of `Tuple.foata w` are those of `List.foata (List.ofFn w)`. -/
theorem foata_apply (w : Fin n → α) (i : Fin n) :
    foata w i = (List.ofFn w).foata[i]'(by simp) :=
  (rfl)

/-- The list of letters of `Tuple.foata w` is the image of the list of letters of `w` under
`List.foata`. -/
@[simp]
theorem ofFn_foata (w : Fin n → α) : List.ofFn (foata w) = (List.ofFn w).foata :=
  List.ext_getElem (by simp) fun i _ _ ↦ by simp [foata_apply]

/-- The Foata map on words of length `n` is injective. -/
theorem foata_injective : Function.Injective (foata : (Fin n → α) → Fin n → α) := fun w w' h ↦
  List.ofFn_injective <| List.foata_injective <| by rw [← ofFn_foata, h, ofFn_foata]

/-- The Foata map rearranges the letters of a word. -/
theorem foata_mem_wordsOfContent {w : Fin n → α} {M : Multiset α} :
    foata w ∈ wordsOfContent n M ↔ w ∈ wordsOfContent n M := by
  rw [mem_wordsOfContent, mem_wordsOfContent, Fin.univ_val_map, Fin.univ_val_map, ofFn_foata,
    Multiset.coe_eq_coe.2 (List.foata_perm _)]

/-- **The Foata map is a bijection of the words with given letters.** -/
theorem bijOn_foata_wordsOfContent (n : ℕ) (M : Multiset α) :
    Set.BijOn foata (wordsOfContent n M : Set (Fin n → α)) (wordsOfContent n M) :=
  ((wordsOfContent n M).finite_toSet.injOn_iff_bijOn_of_mapsTo fun _ hw ↦
    mem_coe.2 (foata_mem_wordsOfContent.2 (mem_coe.1 hw))).1 foata_injective.injOn

/-- The Foata map is a bijection of the words of length `n`. -/
theorem foata_bijective : Function.Bijective (foata : (Fin n → α) → Fin n → α) :=
  ⟨foata_injective, fun w ↦
    let ⟨v, _, hv⟩ := (bijOn_foata_wordsOfContent n _).surjOn
      (mem_coe.2 (mem_wordsOfContent.2 (rfl : univ.val.map w = _)))
    ⟨v, hv⟩⟩

/-- **Foata's theorem** for words of length `n`: the number of inversions of the image of a word
under the Foata map is the major index of the word. -/
@[simp]
theorem card_univ_inversions_foata (w : Fin n → α) :
    #(univ.inversions (foata w)) = maj (descentSet w) := by
  -- A word and the list of its letters have the same statistics.
  have h (F : (Σ m, Fin m → α) → ℕ) (u : Fin n → α) :
      F ⟨_, (List.ofFn u).get⟩ = F ⟨n, u⟩ :=
    congrArg F (List.equivSigmaTuple.right_inv ⟨n, u⟩)
  rw [← h (fun u ↦ #(univ.inversions u.2)), ← h (fun u ↦ maj (descentSet u.2)), ofFn_foata,
    List.card_univ_inversions_get_foata]

end Tuple

/-! ### The generating functions -/

namespace TauCeti

variable {α R : Type*} [LinearOrder α] [CommSemiring R] {n : ℕ} {M : Multiset α}

/-- **MacMahon's theorem on inversions**: over the words with content `M`, the generating function
of the number of inversions is the Gaussian multinomial coefficient of the multiplicities of the
letters in `M`. -/
theorem sum_wordsOfContent_pow_card_inversions (q : R) (hM : M.card = n) :
    ∑ w ∈ wordsOfContent n M, q ^ #(univ.inversions w) = M.toFinsupp.qMultinomial q := by
  -- The identity holds in `ℕ[X]`, where the factorials of the multiplicities cancel, and
  -- specializes to `q`.
  suffices h : ∑ w ∈ wordsOfContent n M, (Polynomial.X : Polynomial ℕ) ^ #(univ.inversions w) =
      M.toFinsupp.qMultinomial Polynomial.X by
    simpa using congrArg (Polynomial.eval₂RingHom (Nat.castRingHom R) q) h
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

end TauCeti
