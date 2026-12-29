/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Fin.Tuple.Standardize
import TauCeti.Data.Fin.Tuple.Sort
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
* `Tuple.pairwise_ofFn_standardize`: equal letters receive increasing ranks from left to right.
* `List.stdWord_map_of_strictMono`, `List.stdWord_stdWord`: the standardization is unchanged by a
  strictly monotone relabelling of the letters, and by standardizing first.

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

/-- Among the letters of the standardization of `v`, those standing for equal letters of `v` occur
in increasing order. The letter `k` of the standardization stands for `v (Tuple.sort v k)`, the
`k`-th smallest letter of `v`, counting from `0`. -/
theorem Tuple.pairwise_ofFn_standardize {α : Type*} [LinearOrder α] {n : ℕ} (v : Fin n → α) :
    (List.ofFn (standardize v)).Pairwise fun a b =>
      (v ∘ sort v) a = (v ∘ sort v) b → a ≤ b := by
  refine List.pairwise_ofFn.mpr fun x y hxy h => (standardize_le_standardize_iff hxy.le).mpr ?_
  simpa [standardize_def] using h.le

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

/-- A standardization is its own standardization. -/
@[simp]
theorem stdWord_stdWord (w : List α) : w.stdWord.stdWord = w.stdWord := by
  rw [stdWord_eq_map_val w, stdWord_map_of_strictMono Fin.val_strictMono]
  simp [map_ofFn, Function.comp_def]

/-- **Destandardization**: replacing each letter `k` of the standardization of `w` by the `k`-th
smallest letter of `w`, counting from `0`, gives `w` back. The replacement is stated in `Option α`,
as `k` ranges over all natural numbers. -/
theorem map_getElem?_mergeSort_stdWord (w : List α) :
    w.stdWord.map (fun k => (w.mergeSort (· ≤ ·))[k]?) = w.map some := by
  refine ext_getElem (by simp) fun k _ _ => ?_
  simp [getElem_mergeSort, Tuple.standardize_def]

end List
