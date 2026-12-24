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

The content of a word counts the occurrences of each letter. It is a monoid homomorphism
`FreeMonoid.content` from the free monoid on `ι` to the finitely supported functions `ι →₀ ℕ`,
written multiplicatively, and it determines a word up to the order of its letters. Its fibers
are finite over every alphabet, finite or not, so a function on words can be summed over the words
of a given content. This is how a series in noncommuting variables is turned into a series in
commuting variables.

## Main definitions

* `FreeMonoid.content`: the number of occurrences of each letter, as a monoid homomorphism.
* `FreeMonoid.wordsOfContent`: the finite set of the words of a given content.

## Main results

* `FreeMonoid.content_eq_ofAdd_iff`: a word has content `n` exactly when its letters form the
  multiset with multiplicities `n`.
* `FreeMonoid.content_eq_content_iff`: two words have the same content exactly when they are
  permutations of each other.
* `FreeMonoid.finite_setOf_content_eq`, `FreeMonoid.ncard_setOf_content_eq`,
  `FreeMonoid.card_wordsOfContent`: the words of content `n` form a finite set with `n.multinomial`
  elements.
* `FreeMonoid.tendstoCofinite_content`: the content map has finite fibers.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999, §6.5,
  p. 197.
* The content of a word and the finite set of the words of a given content are adapted from the
  Axiom formalization of Stanley's book, https://github.com/AxiomMath/EnumerativeCombinatorics,
  commit 21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, by Colin Defant (Apache-2.0):
  `NCPowerSeries.wordsWithContent` in `EnumerativeCombinatorics/Definitions.lean`, and
  `NCPowerSeries.content`, `NCPowerSeries.content_of` and `NCPowerSeries.mem_wordsWithContent` in
  `EnumerativeCombinatorics/NoncommutativeSeries/Basic.lean`.
-/

public section

noncomputable section

open Multiplicative

namespace FreeMonoid

variable {ι : Type*}

/-- The content of a word: the number of occurrences of each letter, as a monoid homomorphism to the
finitely supported functions `ι →₀ ℕ`, written multiplicatively. -/
def content : FreeMonoid ι →* Multiplicative (ι →₀ ℕ) :=
  lift fun i => ofAdd (Finsupp.single i 1)

/-- The content of a one-letter word is one occurrence of that letter. -/
@[simp] theorem content_of (i : ι) : content (of i) = ofAdd (Finsupp.single i 1) :=
  lift_eval_of ..

/-- The multiset whose multiplicities are given by the content of `w` is the multiset of letters
of `w`. -/
@[simp] theorem toMultiset_toAdd_content (w : FreeMonoid ι) :
    Finsupp.toMultiset (content w).toAdd = (w.toList : Multiset ι) := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul i w ih => simp [ih]

/-- The content of a word is the function counting the elements of its multiset of letters. -/
theorem toAdd_content [DecidableEq ι] (w : FreeMonoid ι) :
    (content w).toAdd = Multiset.toFinsupp (w.toList : Multiset ι) :=
  Finsupp.toMultiset_eq_iff.mp (toMultiset_toAdd_content w)

/-- The content of `w` takes the value `w.toList.count i` at the letter `i`. -/
@[simp] theorem toAdd_content_apply [DecidableEq ι] (w : FreeMonoid ι) (i : ι) :
    (content w).toAdd i = w.toList.count i := by
  rw [toAdd_content, Multiset.toFinsupp_apply, Multiset.coe_count]

/-- The multiplicities in the content of a word add up to its length. -/
@[simp] theorem degree_toAdd_content (w : FreeMonoid ι) :
    (content w).toAdd.degree = w.toList.length := by
  rw [← Finsupp.card_toMultiset_eq_degree, toMultiset_toAdd_content, Multiset.coe_card]

/-- A word has content `n` exactly when its letters form the multiset with multiplicities `n`. -/
theorem content_eq_ofAdd_iff {w : FreeMonoid ι} {n : ι →₀ ℕ} :
    content w = ofAdd n ↔ (w.toList : Multiset ι) = Finsupp.toMultiset n := by
  classical
  rw [← ofAdd_toAdd (content w), ofAdd.apply_eq_iff_eq, toAdd_content, Multiset.toFinsupp_eq_iff]

/-- Two words have the same content exactly when they are permutations of each other. -/
theorem content_eq_content_iff {u v : FreeMonoid ι} :
    content u = content v ↔ u.toList.Perm v.toList := by
  rw [← ofAdd_toAdd (content v), content_eq_ofAdd_iff, toMultiset_toAdd_content,
    Multiset.coe_eq_coe]

/-- The content of a word is trivial exactly when the word is empty. -/
@[simp] theorem content_eq_one_iff {w : FreeMonoid ι} : content w = 1 ↔ w = 1 := by
  rw [← map_one content, content_eq_content_iff, toList_one, List.perm_nil, FreeMonoid.ext_iff,
    toList_one]

/-- The number of words of content `n` is the multinomial coefficient of `n`. -/
theorem ncard_setOf_content_eq (n : ι →₀ ℕ) : {w | content w = ofAdd n}.ncard = n.multinomial := by
  classical
  have h := (Finsupp.toMultiset n).natCard_coe_eq_countPerms
  rw [Multiset.countPerms, Finsupp.toMultiset_toFinsupp] at h
  rw [← h, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (toListEquiv.subtypeEquiv fun _ => content_eq_ofAdd_iff)

/-- Over every alphabet, finite or not, there are finitely many words of a given content. -/
theorem finite_setOf_content_eq (n : ι →₀ ℕ) : {w | content w = ofAdd n}.Finite :=
  Set.finite_of_ncard_pos <| by
    rw [ncard_setOf_content_eq, Finsupp.multinomial_eq]
    exact Nat.multinomial_pos _ _

/-- The content map has finite fibers, over every alphabet, so a function on words can be pushed
forward along it by `Filter.TendstoCofinite.mapDomain`. -/
instance tendstoCofinite_content : Filter.TendstoCofinite (content (ι := ι)) :=
  (Filter.tendstoCofinite_iff_finite_preimage_singleton _).mpr <|
    ofAdd.surjective.forall.mpr finite_setOf_content_eq

/-- The finite set of the words of content `n`. -/
def wordsOfContent (n : ι →₀ ℕ) : Finset (FreeMonoid ι) :=
  (finite_setOf_content_eq n).toFinset

/-- A word belongs to `wordsOfContent n` exactly when its content is `n`. -/
@[simp] theorem mem_wordsOfContent {n : ι →₀ ℕ} {w : FreeMonoid ι} :
    w ∈ wordsOfContent n ↔ content w = ofAdd n := by
  simp [wordsOfContent]

/-- The finite set of the words of content `n` has `n.multinomial` elements. -/
@[simp] theorem card_wordsOfContent (n : ι →₀ ℕ) : (wordsOfContent n).card = n.multinomial := by
  rw [wordsOfContent, ← Set.ncard_eq_toFinset_card _ (finite_setOf_content_eq n),
    ncard_setOf_content_eq]

/-- The empty word is the only word of content `0`. -/
@[simp] theorem wordsOfContent_zero : wordsOfContent (0 : ι →₀ ℕ) = {1} := by
  ext w
  simp

end FreeMonoid
