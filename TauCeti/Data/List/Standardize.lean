/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Fin.Tuple.Standardize
import Mathlib.Data.Fintype.Fin
import TauCeti.Data.Fin.Tuple.Sort
import TauCeti.Data.List.Swap
import TauCeti.GroupTheory.Perm.List

/-!
# The standardization of a list

The standardization `List.stdWord w` of a word `w`, given as a list of length `n` over a linearly
ordered alphabet, is the permutation `Tuple.standardize w.get` written as a word in the letters
`0, 1, …, n - 1`: the letters of `w` are replaced by their ranks, equal letters being ranked from
left to right. Replacing each rank `k` by the `k`-th smallest letter of `w` recovers `w`
(`List.map_getElem?_mergeSort_stdWord`).

## Main definitions

* `List.stdWord`: the standardization of a word, as a word of natural numbers.

## Main statements

* `List.stdWord_ofFn`: the standardization of the list of entries of a tuple `v` lists the entries
  of `Tuple.standardize v`.
* `List.stdWord_perm`: the letters of the standardization of a word of length `n` are
  `0, 1, …, n - 1`.
* `List.stdWord_map_of_strictMono`, `List.stdWord_stdWord`: the standardization is unchanged by a
  strictly monotone relabelling of the letters, and by standardizing first.
* `List.stdWord_map_eq_stdWord_map_iff`: two relabellings of a list have the same standardization
  exactly when they compare every entry with the later ones alike.
* `List.getElem_stdWord_le_getElem_stdWord_iff`,
  `List.getElem_stdWord_lt_getElem_stdWord_iff_of_lt`: the standardization preserves the
  comparisons of letters read from left to right.
* `List.getElem_stdWord_lt_countP_iff`, `List.stdWord_filter_stdWord`: the letters of `w` in an
  interval `[a, b)` receive the ranks in an interval, and the subwords formed by these letters and
  by these ranks have the same standardization.
* `List.sortedLE_stdWord_iff`: the standardization is increasing exactly when the word is weakly
  increasing.
* `List.stdWord_append_cons_cons_swap`: exchanging two distinct adjacent letters exchanges
  their ranks.
* `List.stdWord_eq_self_iff`: a word is its own standardization exactly when it is a permutation of
  `0, 1, …, n - 1`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press (1999),
  Section 7.11, p. 321.
* AxiomMath, *EnumerativeCombinatorics*, commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`
  (Colin Defant, Apache-2.0), for `stdWord` (`EnumerativeCombinatorics/Definitions.lean`) and its
  basic lemmas (`EnumerativeCombinatorics/YoungTableau/RSK/Standardization.lean` and
  `EnumerativeCombinatorics/YoungTableau/RSK/Transpose.lean`). There the rank of a letter is
  defined by counting; here it is given by `Tuple.standardize`.
-/

public section

namespace List

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- The **standardization** of a word `w` of length `n`, as a word in `0, 1, …, n - 1`: each letter
is replaced by its rank, equal letters being ranked from left to right. It lists the values of the
permutation `Tuple.standardize w.get`. -/
def stdWord (w : List α) : List ℕ :=
  ofFn fun k => (Tuple.standardize w.get k : ℕ)

theorem stdWord_def (w : List α) :
    w.stdWord = ofFn fun k => (Tuple.standardize w.get k : ℕ) := (rfl)

/-- The standardization of a word is the one-line word of the permutation
`Tuple.standardize w.get`, its letters read as natural numbers. -/
theorem stdWord_eq_map_val (w : List α) :
    w.stdWord = (ofFn (Tuple.standardize w.get)).map Fin.val := by
  simp [stdWord_def, map_ofFn, Function.comp_def]

/-- The standardization of the list of entries of a tuple lists the entries of the standardization
of the tuple. -/
@[simp]
theorem stdWord_ofFn {n : ℕ} (v : Fin n → α) :
    (ofFn v).stdWord = ofFn fun k => (Tuple.standardize v k : ℕ) := by
  rw [stdWord_def]
  -- By definition `equivSigmaTuple` sends a list `l` to `⟨l.length, l.get⟩` and its inverse is
  -- `ofFn`, so `(ofFn v).get` is `v` up to the identification of the two lengths.
  exact congrArg (fun p : Σ n, Fin n → α => ofFn fun k => (Tuple.standardize p.2 k : ℕ))
    (equivSigmaTuple.apply_symm_apply ⟨n, v⟩)

@[simp]
theorem stdWord_nil : ([] : List α).stdWord = [] := by
  simp [stdWord_def]

/-- Standardization preserves the length of a word. -/
@[simp]
theorem length_stdWord (w : List α) : w.stdWord.length = w.length := by
  simp [stdWord_def]

/-- The `k`-th letter of the standardization of `w` is the rank of the `k`-th letter of `w`. -/
@[simp]
theorem getElem_stdWord (w : List α) (k : ℕ) (hk : k < w.stdWord.length) :
    w.stdWord[k] = Tuple.standardize w.get ⟨k, by simpa using hk⟩ := by
  simp [stdWord_def]

/-- The letters of the standardization of a word of length `n` are `0, 1, …, n - 1`, each occurring
once. -/
theorem stdWord_perm (w : List α) : w.stdWord.Perm (range w.length) := by
  rw [stdWord_def]
  exact (Tuple.standardize w.get).ofFn_val_perm_range

/-- Standardization preserves the weak order of two positions read from left to right. -/
theorem getElem_stdWord_le_getElem_stdWord_iff {w : List α} {i j : ℕ} (hij : i ≤ j)
    (hj : j < w.length) :
    w.stdWord[i]'(by simpa using hij.trans_lt hj) ≤ w.stdWord[j]'(by simpa using hj) ↔
      w[i]'(hij.trans_lt hj) ≤ w[j] := by
  simp only [getElem_stdWord]
  exact Tuple.standardize_le_standardize_iff (Fin.mk_le_mk.mpr hij)

/-- Standardization preserves strict decreases: the later letter is smaller than the earlier one
exactly when its rank is smaller. -/
theorem getElem_stdWord_lt_getElem_stdWord_iff_of_lt {w : List α} {i j : ℕ} (hij : i < j)
    (hj : j < w.length) :
    w.stdWord[j]'(by simpa using hj) < w.stdWord[i]'(by simpa using hij.trans hj) ↔
      w[j] < w[i]'(hij.trans hj) := by
  simp only [getElem_stdWord]
  exact Tuple.standardize_lt_standardize_iff_of_lt w.get (Fin.mk_lt_mk.mpr hij)

/-- **The standardization of a word is weakly increasing exactly when the word is.** -/
@[simp]
theorem sortedLE_stdWord_iff {w : List α} :
    w.stdWord.SortedLE ↔ w.SortedLE := by
  simp only [sortedLE_iff_pairwise, pairwise_iff_getElem, length_stdWord]
  exact forall₅_congr fun i j _ hj hij => getElem_stdWord_le_getElem_stdWord_iff hij.le hj

/-- **The ranks of the letters less than `a`**: a letter of `w` is less than `a` exactly when its
rank is less than the number of letters less than `a`. -/
theorem getElem_stdWord_lt_countP_iff {w : List α} {k : ℕ} (hk : k < w.length) (a : α) :
    w.stdWord[k]'(by simpa using hk) < w.countP (· < a) ↔ w[k] < a := by
  have hcard : w.countP (· < a) =
      (Finset.univ.filter fun i => (w.get ∘ Tuple.sort w.get) i < a).card := by
    conv_lhs => rw [← ofFn_get w, countP_ofFn]
    exact (Finset.card_equiv (Tuple.sort w.get) (by simp)).symm
  rw [getElem_stdWord, hcard, Tuple.lt_card_lt_iff_apply_lt_of_monotone (Tuple.monotone_sort _)]
  simp [Tuple.standardize_def]

/-- Swapping two distinct adjacent letters swaps their ranks in the standardization. The ranks
of the prefix and of the suffix stay where they are. -/
theorem stdWord_append_cons_cons_swap {p q : List α} {a b : α} (hab : a ≠ b) {P Q : List ℕ}
    {A B : ℕ} (hP : P.length = p.length) (h : (p ++ a :: b :: q).stdWord = P ++ A :: B :: Q) :
    (p ++ b :: a :: q).stdWord = P ++ B :: A :: Q := by
  set w := p ++ a :: b :: q
  have hlen : w.length = p.length + q.length + 2 := by simp [w]; omega
  let i : Fin w.length := ⟨p.length, by omega⟩
  let j : Fin w.length := ⟨p.length + 1, by omega⟩
  have hwi : w.get i = a := by
    have h : w[(i : ℕ)]? = some a := by simp [w, i]
    simpa using h
  have hwj : w.get j = b := by
    have h : w[(j : ℕ)]? = some b := by simp [w, j]
    simpa using h
  have hw' : p ++ b :: a :: q = ofFn (w.get ∘ Equiv.swap i j) :=
    append_cons_cons_eq_ofFn_comp_swap p q a b (ofFn_get w).symm rfl rfl
  rw [hw', stdWord_ofFn,
    Tuple.standardize_comp_swap (v := w.get) (i := i) (j := j) rfl (by rwa [hwi, hwj])]
  simp only [Equiv.Perm.mul_apply]
  refine (append_cons_cons_eq_ofFn_comp_swap P Q A B
    (f := fun k => (Tuple.standardize w.get k : ℕ)) (i := i) (j := j) ?_ hP.symm
    (by simp [j, hP])).symm
  rw [← h, stdWord_def]

/-- The letters of the standardization of a word of length `n` are the numbers less than `n`. -/
@[simp]
theorem mem_stdWord {w : List α} {k : ℕ} : k ∈ w.stdWord ↔ k < w.length := by
  rw [w.stdWord_perm.mem_iff, mem_range]

/-- The standardization of a word has distinct letters. -/
theorem nodup_stdWord (w : List α) : w.stdWord.Nodup :=
  w.stdWord_perm.nodup_iff.mpr nodup_range

/-- A strictly monotone relabelling of the letters of a word does not change its standardization. -/
theorem stdWord_map_of_strictMono {f : α → β} (hf : StrictMono f) (w : List α) :
    (w.map f).stdWord = w.stdWord := by
  conv_lhs => rw [← ofFn_get w, map_ofFn, stdWord_ofFn, Tuple.standardize_comp_of_strictMono hf]
  rw [stdWord_def]

/-- **Two relabellings of a list have the same standardization exactly when they compare alike**:
for every entry `x` of `l` and every later entry `y`, the letters `f x` and `f y` weakly increase
exactly when `g x` and `g y` do. The two relabellings may be over different alphabets. -/
theorem stdWord_map_eq_stdWord_map_iff {ι : Type*} {l : List ι} {f : ι → α} {g : ι → β} :
    (l.map f).stdWord = (l.map g).stdWord ↔ l.Pairwise fun x y => f x ≤ f y ↔ g x ≤ g y := by
  obtain ⟨n, v, rfl⟩ : ∃ n, ∃ v : Fin n → ι, l = ofFn v := ⟨_, _, (ofFn_get l).symm⟩
  rw [map_ofFn, map_ofFn, stdWord_ofFn, stdWord_ofFn, ofFn_inj, pairwise_ofFn]
  simp only [funext_iff, Fin.val_inj, ← Equiv.ext_iff, Tuple.standardize_eq_standardize_iff,
    Function.comp_apply]

/-- **Standardization and intervals of letters**: the letters of `w` in `[a, b)`, and the letters of
its standardization from the number of letters of `w` less than `a` up to the number of letters of
`w` less than `b`, form words with the same standardization. -/
theorem stdWord_filter_stdWord (w : List α) (a b : α) :
    (w.stdWord.filter (· ∈ Set.Ico (w.countP (· < a)) (w.countP (· < b)))).stdWord =
      (w.filter (· ∈ Set.Ico a b)).stdWord := by
  have hw : w.stdWord = (finRange w.length).map fun i => (Tuple.standardize w.get i : ℕ) := by
    rw [stdWord_def, ofFn_eq_map]
  have h (i : Fin w.length) (c : α) :
      (Tuple.standardize w.get i : ℕ) < w.countP (· < c) ↔ w.get i < c := by
    simpa only [getElem_stdWord, get_eq_getElem] using getElem_stdWord_lt_countP_iff i.isLt c
  conv_rhs => rw [← ofFn_get w, ofFn_eq_map, filter_map]
  rw [hw, filter_map, filter_congr (q := (· ∈ Set.Ico a b) ∘ w.get) fun i _ => by
    simp only [Function.comp_apply, Set.mem_Ico, ← not_lt, h]]
  refine stdWord_map_eq_stdWord_map_iff.mpr
    (((pairwise_lt_finRange _).sublist filter_sublist).imp fun hij => ?_)
  exact Tuple.standardize_le_standardize_iff hij.le

/-- **Destandardization**: replacing each letter `k` of the standardization of `w` by the `k`-th
smallest letter of `w`, counting from `0`, gives `w` back. The replacement is stated in `Option α`,
as `k` ranges over all natural numbers. -/
theorem map_getElem?_mergeSort_stdWord (w : List α) :
    w.stdWord.map (fun k => (w.mergeSort (· ≤ ·))[k]?) = w.map some := by
  refine ext_getElem (by simp) fun k _ _ => ?_
  simp [getElem_mergeSort, Tuple.standardize_def]

/-- A word of length `n` is its own standardization exactly when its letters are `0, 1, …, n - 1`,
each occurring once. -/
theorem stdWord_eq_self_iff {w : List ℕ} : w.stdWord = w ↔ w.Perm (range w.length) := by
  refine ⟨fun h => by simpa only [h] using w.stdWord_perm, fun h => ?_⟩
  -- The `k`-th smallest letter of `w` is `k`, so destandardization changes nothing.
  have hsort : w.mergeSort (· ≤ ·) = range w.length :=
    ((mergeSort_perm w _).trans h).eq_of_pairwise' (pairwise_mergeSort' _ w) pairwise_le_range
  refine map_injective_iff.mpr (Option.some_injective ℕ) ?_
  rw [← map_getElem?_mergeSort_stdWord w, hsort]
  exact map_congr_left fun k hk => (getElem?_range (mem_stdWord.mp hk)).symm

/-- A standardization is its own standardization. -/
@[simp]
theorem stdWord_stdWord (w : List α) : w.stdWord.stdWord = w.stdWord :=
  stdWord_eq_self_iff.mpr (by simpa using w.stdWord_perm)

end List
