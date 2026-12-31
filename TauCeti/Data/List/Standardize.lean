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
* `List.stdWord_map_of_strictMono`, `List.stdWord_stdWord`: the standardization is unchanged by a
  strictly monotone relabelling of the letters, and by standardizing first.
* `List.stdWord_map_eq_stdWord_map_iff`: two relabellings of a list have the same standardization
  exactly when they compare every entry with the later ones alike.
* `List.stdWord_getElem_le_stdWord_getElem_iff`, `List.stdWord_getElem_lt_stdWord_getElem_iff`:
  the standardization preserves the comparisons of letters read from left to right.
* `List.stdWord_ofFn_comp_swap`, `List.stdWord_append_cons_cons_swap`: exchanging two distinct
  adjacent letters exchanges their ranks.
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
theorem stdWord_getElem_le_stdWord_getElem_iff {w : List α} {i j : ℕ} (hij : i ≤ j)
    (hj : j < w.length) :
    w.stdWord[i]'(by simpa using hij.trans_lt hj) ≤ w.stdWord[j]'(by simpa using hj) ↔
      w[i]'(hij.trans_lt hj) ≤ w[j] := by
  simp only [getElem_stdWord]
  exact Tuple.standardize_le_standardize_iff (Fin.mk_le_mk.mpr hij)

/-- Standardization preserves strict decreases: the later letter is smaller than the earlier one
exactly when its rank is smaller. -/
theorem stdWord_getElem_lt_stdWord_getElem_iff {w : List α} {i j : ℕ} (hij : i < j)
    (hj : j < w.length) :
    w.stdWord[j]'(by simpa using hj) < w.stdWord[i]'(by simpa using hij.trans hj) ↔
      w[j] < w[i]'(hij.trans hj) := by
  simp only [getElem_stdWord]
  exact Tuple.standardize_lt_standardize_iff_of_lt w.get (Fin.mk_lt_mk.mpr hij)

/-- Exchanging two adjacent entries of different values of a tuple exchanges their ranks. -/
theorem stdWord_ofFn_comp_swap {n : ℕ} (v : Fin n → α) {i j : Fin n}
    (hij : (j : ℕ) = i + 1) (hv : v i ≠ v j) :
    (ofFn (v ∘ Equiv.swap i j)).stdWord =
      ofFn fun k => (Tuple.standardize v (Equiv.swap i j k) : ℕ) := by
  rw [stdWord_ofFn]
  congr 1
  funext k
  rw [Tuple.standardize_def, Tuple.sort_comp_swap hij hv, mul_inv_rev, Equiv.swap_inv,
    Equiv.Perm.mul_apply, ← Tuple.standardize_def]

omit [LinearOrder α] in
private theorem getElem?_append_cons_cons {γ : Type*} (p q : List γ) (a b : γ) (k : ℕ) :
    (p ++ a :: b :: q)[k]? =
      if k < p.length then p[k]?
      else if k = p.length then some a
      else if k = p.length + 1 then some b
      else q[k - (p.length + 2)]? := by
  split_ifs with h₀ h₁ h₂
  · exact getElem?_append_left h₀
  · subst h₁
    rw [getElem?_append_right le_rfl]
    simp
  · subst h₂
    rw [getElem?_append_right (Nat.le_succ _)]
    simp
  · rw [getElem?_append_right (by omega)]
    have hk : k - p.length = (k - (p.length + 2)) + 2 := by omega
    rw [hk]
    simp

omit [LinearOrder α] in
private theorem append_swap_eq_ofFn {γ : Type*} {n : ℕ} (p q : List γ) (a b : γ)
    {f : Fin n → γ} (hf : p ++ a :: b :: q = ofFn f) {i j : Fin n}
    (hi : (i : ℕ) = p.length) (hj : (j : ℕ) = p.length + 1) :
    p ++ b :: a :: q = ofFn (f ∘ Equiv.swap i j) := by
  have hlen : (p ++ b :: a :: q).length = n := by
    have := congrArg List.length hf
    simpa using this
  refine ext_getElem? fun k => ?_
  rw [List.getElem?_ofFn]
  split_ifs with hk
  · have hfk : (p ++ a :: b :: q)[(Equiv.swap i j ⟨k, hk⟩ : ℕ)]? =
        some (f (Equiv.swap i j ⟨k, hk⟩)) := by
      rw [hf, List.getElem?_ofFn]
      simp
    rw [Function.comp_apply, ← hfk]
    by_cases hki : (⟨k, hk⟩ : Fin n) = i
    · have hk' : k = p.length := (congrArg Fin.val hki).trans hi
      rw [hki, Equiv.swap_apply_left, hj, hk']
      simp
    by_cases hkj : (⟨k, hk⟩ : Fin n) = j
    · have hk' : k = p.length + 1 := (congrArg Fin.val hkj).trans hj
      rw [hkj, Equiv.swap_apply_right, hi, hk']
      simp
    · have h₀ : k ≠ p.length := fun h => hki (Fin.ext (h.trans hi.symm))
      have h₁ : k ≠ p.length + 1 := fun h => hkj (Fin.ext (h.trans hj.symm))
      rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
      simp [getElem?_append_cons_cons, h₀, h₁]
  · exact getElem?_eq_none (by omega)

omit [LinearOrder α] in
private theorem exists_append_cons_cons {γ : Type*} (l : List γ) {k : ℕ}
    (hk : k + 1 < l.length) :
    ∃ (P Q : List γ) (A B : γ), P.length = k ∧ l = P ++ A :: B :: Q := by
  have h₀ : k < l.length := Nat.lt_of_succ_lt hk
  refine ⟨l.take k, l.drop (k + 2), l[k], l[k + 1], ?_, ?_⟩
  · simp [Nat.min_eq_left h₀.le]
  · rw [← drop_eq_getElem_cons hk, ← drop_eq_getElem_cons h₀, take_append_drop]

/-- Swapping two distinct adjacent letters swaps their ranks in the standardization. The ranks
of the prefix and of the suffix stay where they are. -/
theorem stdWord_append_cons_cons_swap (p q : List α) {a b : α} (hab : a ≠ b) :
    ∃ (P Q : List ℕ) (A B : ℕ), P.length = p.length ∧
      (p ++ a :: b :: q).stdWord = P ++ A :: B :: Q ∧
      (p ++ b :: a :: q).stdWord = P ++ B :: A :: Q := by
  set w := p ++ a :: b :: q
  have hlen : w.length = p.length + q.length + 2 := by simp [w]; omega
  let i : Fin w.length := ⟨p.length, by omega⟩
  let j : Fin w.length := ⟨p.length + 1, by omega⟩
  -- Identify the two distinct adjacent letters.
  have hwi : w.get i = a := by
    have h : w[(i : ℕ)]? = some a := by simp [w, i]
    simpa using h
  have hwj : w.get j = b := by
    have h : w[(j : ℕ)]? = some b := by simp [w, j]
    simpa using h
  -- Write the word with the exchanged letters as a reordered tuple.
  have hw' : p ++ b :: a :: q = ofFn (w.get ∘ Equiv.swap i j) :=
    append_swap_eq_ofFn p q a b (ofFn_get w).symm rfl rfl
  -- Compute the standardization of the reordered tuple.
  have hwstd : (p ++ b :: a :: q).stdWord =
      ofFn fun t => (Tuple.standardize w.get (Equiv.swap i j t) : ℕ) := by
    rw [hw', stdWord_ofFn_comp_swap w.get (i := i) (j := j) rfl (by rwa [hwi, hwj])]
  -- Split the standardization at the two exchanged positions and compare entrywise.
  obtain ⟨P, Q, A, B, hP, hsplit⟩ :=
    exists_append_cons_cons w.stdWord (k := p.length) (by simp; omega)
  refine ⟨P, Q, A, B, hP, hsplit, ?_⟩
  rw [hwstd]
  refine (append_swap_eq_ofFn P Q A B (f := fun k => (Tuple.standardize w.get k : ℕ))
    (i := i) (j := j) ?_ hP.symm (by simp [j, hP])).symm
  rw [← hsplit, stdWord_def]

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
