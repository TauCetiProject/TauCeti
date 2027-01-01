/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Fin.Tuple.Standardize
import Mathlib.Order.SuccPred.Nat
import TauCeti.Data.Fin.Tuple.Sort
import TauCeti.Data.List.Swap
import TauCeti.GroupTheory.Perm.List
import TauCeti.Order.Monotone.Basic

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
* `List.stdWord_map_eq_stdWord_iff`: a monotone relabelling leaves the standardization unchanged
  exactly when it is strictly monotone on the inversions of the word.
* `List.pairwise_lt_imp_map_lt_iff_pairwise_map_eq_imp_le`: this condition holds exactly when the
  letters with the same image occur in weakly increasing order, which is the form used by
  `TauCeti.robinsonSchensted_map`.
* `List.exists_monotone_map_stdWord_eq`: every word is a monotone relabelling of its
  standardization.
* `List.getElem_stdWord_le_getElem_stdWord_iff`,
  `List.getElem_stdWord_lt_getElem_stdWord_iff_of_lt`: the standardization preserves the
  comparisons of letters read from left to right.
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

/-- **Two relabellings of a list have the same standardization exactly when they compare alike**:
for every entry `x` of `l` and every later entry `y`, the letters `f x` and `f y` weakly increase
exactly when `g x` and `g y` do. The two relabellings may be over different alphabets. -/
theorem stdWord_map_eq_stdWord_map_iff {ι : Type*} {l : List ι} {f : ι → α} {g : ι → β} :
    (l.map f).stdWord = (l.map g).stdWord ↔ l.Pairwise fun x y => f x ≤ f y ↔ g x ≤ g y := by
  obtain ⟨n, v, rfl⟩ : ∃ n, ∃ v : Fin n → ι, l = ofFn v := ⟨_, _, (ofFn_get l).symm⟩
  rw [map_ofFn, map_ofFn, stdWord_ofFn, stdWord_ofFn, ofFn_inj, pairwise_ofFn]
  simp only [funext_iff, Fin.val_inj, ← Equiv.ext_iff, Tuple.standardize_eq_standardize_iff,
    Function.comp_apply]

/-- A monotone map `f` from a linear order is strictly monotone on the inversions of a word
exactly when the letters with the same image under `f` occur in weakly increasing order. -/
theorem pairwise_lt_imp_map_lt_iff_pairwise_map_eq_imp_le {γ : Type*} [PartialOrder γ] {f : α → γ}
    (hf : Monotone f) {w : List α} :
    (w.Pairwise fun a b => b < a → f b < f a) ↔ w.Pairwise fun a b => f a = f b → a ≤ b :=
  Pairwise.iff fun _ _ => ⟨fun h he => not_lt.mp fun hba => (h hba).ne he.symm,
    fun h hba => (hf.lt_iff_lt_of_eq_imp_le h).mpr hba⟩

/-- **A monotone relabelling of the letters leaves the standardization unchanged exactly when it is
strictly monotone on the inversions of the word**, the pairs of a letter and a smaller letter after
it. -/
theorem stdWord_map_eq_stdWord_iff {f : α → β} (hf : Monotone f) {w : List α} :
    (w.map f).stdWord = w.stdWord ↔ w.Pairwise fun a b => b < a → f b < f a := by
  have h := stdWord_map_eq_stdWord_map_iff (l := w) (f := f) (g := id)
  rw [map_id] at h
  refine h.trans <| Pairwise.iff fun a b => ⟨fun hab hba => ?_, fun hab => ⟨fun hle => ?_, @hf a b⟩⟩
  · exact not_le.mp fun hle => hba.not_ge (hab.mp hle)
  · exact not_lt.mp fun hba => (hab hba).not_ge hle

/-- A strictly monotone relabelling of the letters of a word does not change its standardization. -/
theorem stdWord_map_of_strictMono {f : α → β} (hf : StrictMono f) (w : List α) :
    (w.map f).stdWord = w.stdWord :=
  (stdWord_map_eq_stdWord_iff hf.monotone).mpr (pairwise_of_forall fun _ _ h => hf h)

/-- **Destandardization**: replacing each letter `k` of the standardization of `w` by the `k`-th
smallest letter of `w`, counting from `0`, gives `w` back. The replacement is stated in `Option α`,
as `k` ranges over all natural numbers. -/
theorem map_getElem?_mergeSort_stdWord (w : List α) :
    w.stdWord.map (fun k => (w.mergeSort (· ≤ ·))[k]?) = w.map some := by
  refine ext_getElem (by simp) fun k _ _ => ?_
  simp [getElem_mergeSort, Tuple.standardize_def]

/-- **Destandardization by a monotone relabelling**: every word is the image of its standardization
under a monotone map. -/
theorem exists_monotone_map_stdWord_eq [Nonempty α] (w : List α) :
    ∃ f : ℕ → α, Monotone f ∧ w.stdWord.map f = w := by
  let g (k : ℕ) : α := (w.mergeSort (· ≤ ·)).getD k (Classical.arbitrary α)
  have hg {k : ℕ} (hk : k < w.length) : (w.mergeSort (· ≤ ·))[k]? = some (g k) := by
    simp [g, hk]
  have hmono : MonotoneOn g (Set.Iio w.length) := fun k hk l hl hkl => by
    have h := (pairwise_mergeSort' (· ≤ ·) w).sortedLE.getElem_le_getElem_of_le
      (hi := by simpa using hk) (hj := by simpa using hl) hkl
    simpa [g, Set.mem_Iio.mp hk, Set.mem_Iio.mp hl] using h
  obtain ⟨f, hf, h⟩ := hmono.exists_monotone_eqOn_Iio
  refine ⟨f, hf, map_injective_iff.mpr (Option.some_injective α) ?_⟩
  rw [← map_getElem?_mergeSort_stdWord w, map_map]
  refine map_congr_left fun k hk => ?_
  rw [hg (mem_stdWord.mp hk), h (mem_stdWord.mp hk), Function.comp_apply]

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
