/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.TendstoCofinite
import TauCeti.Data.Finsupp.Multiset
import TauCeti.Data.Nat.Choose.Multinomial

/-!
# The content of a word

The content of a word `w` over an alphabet `ι` is the finitely supported function `ι →₀ ℕ` counting
the occurrences of each letter in `w`. It is the image of `w` in the free commutative monoid on `ι`,
and `FreeMonoid.content` is the monoid homomorphism `FreeMonoid ι →* Multiplicative (ι →₀ ℕ)` that
computes it. On the underlying list it is the sum of the unit vectors of the letters
(`FreeMonoid.toAdd_content`), so the words of content `n` are the lists in
`TauCeti.GradedAlgebra.MultidegreeWords n`. Two words have the same content exactly when they are
rearrangements of each other (`FreeMonoid.content_eq_content_iff`).

Over every alphabet, finite or not, the words of a given content `n` form a finite set
(`FreeMonoid.finite_setOfPred_content_eq`), and their number is the multinomial coefficient
`Finsupp.multinomial n` (`FreeMonoid.ncard_setOfPred_content_eq`). So a function on words can be
summed over the words of each content without any convergence condition, by
`Filter.TendstoCofinite.mapDomain`. `FreeMonoid.wordsOfContent n` is that finite set, as a `Finset`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999,
  Section 6.5, p. 197.
* C. Defant, https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa (Apache-2.0). The content, its multiplicativity, its
  value on letters and the finite set of words of a given content are adapted from
  `EnumerativeCombinatorics.NCPowerSeries.content`, `content_mul`, `content_of` and
  `mem_wordsWithContent` in `EnumerativeCombinatorics/NoncommutativeSeries/Basic.lean`, and from
  `wordsWithContent` in `EnumerativeCombinatorics/Definitions.lean`.
-/

public section

noncomputable section

open Multiplicative (ofAdd)

namespace FreeMonoid

variable {ι : Type*}

/-- The content of a word: the number of occurrences of each letter, as a monoid homomorphism from
words to finitely supported functions `ι →₀ ℕ`, written multiplicatively. -/
def content : FreeMonoid ι →* Multiplicative (ι →₀ ℕ) :=
  lift fun i => ofAdd (Finsupp.single i 1)

@[simp] theorem content_of (i : ι) : content (of i) = ofAdd (Finsupp.single i 1) := by
  simp [content]

/-- The content of a word is the sum of the unit vectors of its letters. -/
theorem toAdd_content (w : FreeMonoid ι) :
    (content w).toAdd = (w.toList.map fun i => Finsupp.single i 1).sum := by
  simp [content, lift_apply, toAdd_list_sum, Function.comp_def]

/-- The value of the content of a word at a letter is the number of occurrences of that letter. -/
@[simp] theorem toAdd_content_apply [DecidableEq ι] (w : FreeMonoid ι) (i : ι) :
    (content w).toAdd i = w.toList.count i := by
  simp [toAdd_content, List.sum_map_single_one_apply]

/-- The total degree of the content of a word is the length of the word. -/
@[simp] theorem degree_toAdd_content (w : FreeMonoid ι) :
    (content w).toAdd.degree = w.toList.length :=
  (List.length_eq_degree_of_sum_map_single_one (toAdd_content w).symm).symm

/-- The multiset whose multiplicities are given by the content of `w` is the multiset of letters
of `w`. -/
@[simp] theorem toMultiset_toAdd_content (w : FreeMonoid ι) :
    Finsupp.toMultiset (content w).toAdd = (w.toList : Multiset ι) := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul i w ih => simp [ih]

/-- The content of a word is the multiset of its letters, read as a finitely supported function. -/
theorem toAdd_content_eq_toFinsupp [DecidableEq ι] (w : FreeMonoid ι) :
    (content w).toAdd = Multiset.toFinsupp (w.toList : Multiset ι) := by
  ext i
  simp

/-- A word has content `n` exactly when its multiset of letters is the multiset of `n`. -/
theorem content_eq_ofAdd_iff {w : FreeMonoid ι} {n : ι →₀ ℕ} :
    content w = ofAdd n ↔ (w.toList : Multiset ι) = Finsupp.toMultiset n := by
  classical
  rw [← ofAdd.symm_apply_eq, Multiplicative.ofAdd_symm_eq, toAdd_content_eq_toFinsupp,
    Multiset.toFinsupp_eq_iff]

/-- Two words have the same content exactly when they are rearrangements of each other. -/
theorem content_eq_content_iff {v w : FreeMonoid ι} :
    content v = content w ↔ v.toList.Perm w.toList := by
  classical
  rw [← Multiplicative.toAdd.apply_eq_iff_eq, toAdd_content_eq_toFinsupp,
    toAdd_content_eq_toFinsupp, Multiset.toFinsupp.apply_eq_iff_eq, Multiset.coe_eq_coe]

/-- Only the empty word has trivial content. -/
@[simp] theorem content_eq_one_iff {w : FreeMonoid ι} : content w = 1 ↔ w = 1 := by
  rw [← map_one content, content_eq_content_iff, toList_one, List.perm_nil,
    FreeMonoid.ext_iff, toList_one]

/-- The number of words of content `n` is the multinomial coefficient of `n`. -/
theorem ncard_setOfPred_content_eq (n : ι →₀ ℕ) :
    {w : FreeMonoid ι | content w = ofAdd n}.ncard = n.multinomial := by
  classical
  have e : {w : FreeMonoid ι | content w = ofAdd n} ≃
      {l : List ι // (l : Multiset ι) = Finsupp.toMultiset n} :=
    toListEquiv.subtypeEquiv fun _ => content_eq_ofAdd_iff
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Multiset.natCard_coe_eq_countPerms,
    Multiset.countPerms, Finsupp.toMultiset_toFinsupp]

/-- Over every alphabet, the words of a given content form a finite set. -/
theorem finite_setOfPred_content_eq (n : ι →₀ ℕ) :
    {w : FreeMonoid ι | content w = ofAdd n}.Finite := by
  refine Set.finite_of_ncard_ne_zero ?_
  rw [ncard_setOfPred_content_eq, Finsupp.multinomial_eq]
  exact (Nat.multinomial_pos _ _).ne'

/-- The content map has finite fibers, so functions on words can be summed along it. -/
instance tendstoCofinite_toAdd_content :
    Filter.TendstoCofinite fun w : FreeMonoid ι => (content w).toAdd :=
  (Filter.tendstoCofinite_iff_finite_preimage_singleton _).2 fun n => by
    simpa [Set.preimage, ← ofAdd.symm_apply_eq] using finite_setOfPred_content_eq n

/-- The content map has finite fibers, over every alphabet, so a function on words can be pushed
forward along it by `Filter.TendstoCofinite.mapDomain`. -/
instance tendstoCofinite_content : Filter.TendstoCofinite (content (ι := ι)) :=
  (Filter.tendstoCofinite_iff_finite_preimage_singleton _).mpr <|
    Multiplicative.ofAdd.surjective.forall.mpr finite_setOfPred_content_eq

/-- The finite set of the words of content `n`. -/
def wordsOfContent (n : ι →₀ ℕ) : Finset (FreeMonoid ι) :=
  (finite_setOfPred_content_eq n).toFinset

/-- A word belongs to `wordsOfContent n` exactly when its content is `n`. -/
@[simp] theorem mem_wordsOfContent {n : ι →₀ ℕ} {w : FreeMonoid ι} :
    w ∈ wordsOfContent n ↔ content w = ofAdd n := by
  simp [wordsOfContent]

/-- The finite set of the words of content `n` has `n.multinomial` elements. -/
@[simp] theorem card_wordsOfContent (n : ι →₀ ℕ) : (wordsOfContent n).card = n.multinomial := by
  rw [wordsOfContent, ← Set.ncard_eq_toFinset_card _ (finite_setOfPred_content_eq n),
    ncard_setOfPred_content_eq]

/-- The empty word is the only word of content `0`. -/
@[simp] theorem wordsOfContent_zero : wordsOfContent (0 : ι →₀ ℕ) = {1} := by
  ext w
  simp

end FreeMonoid
