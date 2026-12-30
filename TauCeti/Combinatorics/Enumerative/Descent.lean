/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.OrderDual
public import TauCeti.Data.Fin.Tuple.Standardize
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import TauCeti.Order.Fin.Adjacent

/-!
# Descent sets of words, the major index and the comajor index

A *descent* of a word `u : Fin n → L` is a position `i`, counted from `0`, at which the next letter
is smaller, `u (i + 1) < u i`. The descents form the **descent set** `TauCeti.descentSet u`, a
subset of `{0, …, n - 2}`. With positions counted from `1` it is the subset
`TauCeti.descentSubset u` of `{1, …, n - 1}`, which is the descent set `D(u)` of Stanley's
*Enumerative Combinatorics*. A word and its standardization `Tuple.standardize u` have the same
descents (`TauCeti.descentSet_standardize`).

For a set `D` of positions, the **major index** is `maj(D) = ∑_(i ∈ D) (i + 1)` (`TauCeti.maj`),
and for positions in a word of length `n` the **comajor index** is
`comaj(D) = ∑_(i ∈ D) (n - 1 - i)` (`TauCeti.comaj`); the major and comajor indices of a word are
those of its descent set. With positions counted from `1`, they are the sums of `s` and of `n - s`
over the positions `s` (`TauCeti.sum_descentSubset` and `TauCeti.sum_sub_descentSubset`). Reading a
word backwards, with the order of the letters reversed, exchanges the two
(`TauCeti.comaj_descentSet_toDual_comp_rev`).

## Main definitions

* `TauCeti.descentSet u`: the positions `i` of a word `u : Fin n → L` with `u (i + 1) < u i`.
* `TauCeti.descentSubset u`: the positions `i + 1` for the descents `i` of `u`.
* `TauCeti.maj D`: the major index `∑_(i ∈ D) (i + 1)` of a set `D` of positions.
* `TauCeti.comaj D n`: the comajor index `∑_(i ∈ D) (n - 1 - i)` of a set `D` of positions in a
  word of length `n`.
* `Equiv.Perm.imaj σ`: the major index of the word of `σ⁻¹`, for a permutation `σ` of `Fin n`.

## Main results

* `TauCeti.mem_descentSet`, `TauCeti.mem_descentSet_iff_lt`,
  `TauCeti.mem_descentSet_iff_succ_lt`: membership in the descent set.
* `TauCeti.descentSet_comp_cast`, `TauCeti.descentSubset_comp_cast`: reindexing along an equality of
  lengths preserves the descent set.
* `TauCeti.descentSet_eq_iff`: which finite set is the descent set of a word.
* `TauCeti.descentSet_eq_filter_iff`: when the descent set is the set of the positions in
  `{0, …, n - 2}` with a given property. With positions counted from `1` this is
  `TauCeti.descentSubset_eq_filter_iff`.
* `TauCeti.descentSet_subset_range`, `TauCeti.descentSubset_subset_Icc`: the descent set of a word
  of length `n` lies in `{0, …, n - 2}`, and in `{1, …, n - 1}` with positions counted from `1`.
  So it has at most `n - 1` elements (`TauCeti.card_descentSet_le`).
* `StrictMono.descentSet_comp`: relabelling the letters along a strictly monotone map preserves the
  descent set.
* `TauCeti.descentSet_eq_empty_iff`, `TauCeti.descentSubset_eq_empty_iff`: a word has no descents
  exactly when it is weakly increasing.
* `TauCeti.mem_descentSet_comp_castAdd`, `TauCeti.mem_descentSet_comp_natAdd`: the descents of the
  first `k` and of the last `l` letters of a word of length `k + l`; with positions counted from
  `1`, `TauCeti.mem_descentSubset_comp_castAdd` and `TauCeti.mem_descentSubset_comp_natAdd`.
* `TauCeti.lt_of_mem_descentSet`: a descent `i` satisfies `i + 1 < n`.
* `TauCeti.descentSet_standardize`: standardization preserves the descent set.
* `TauCeti.maj_le_choose_two`, `TauCeti.maj_descentSet_le_choose_two`: the major index of a
  set of positions in `{0, …, n - 2}`, such as the descent set of a word of length `n`, is at most
  `C(n, 2)`. The comajor index of any set of positions is too (`Finset.comaj_le_choose_two`).
* `Finset.sum_card_filter_lt_eq_comaj`: `comaj(D)` is the sum over the positions `i < n` of the
  number of elements of `D` below `i`.
* `TauCeti.maj_add_comaj`: `maj(D) + comaj(D) = n |D|` for positions below `n`.
* `TauCeti.maj_add_maj_sdiff`, `Finset.comaj_add_comaj_sdiff`: the major indices, and the comajor
  indices, of complementary subsets of `{0, …, n - 2}` add up to `n (n - 1) / 2`. The statement for
  the comajor indices allows further positions, since they contribute `0`.
* `TauCeti.comaj_image_sub`: the mirror image `{n - 2 - i : i ∈ D}` of `D ⊆ {0, …, n - 2}` has the
  comajor index `maj(D)`.
* `TauCeti.mem_descentSet_toDual_comp_rev`, `TauCeti.descentSet_toDual_comp_rev`: reading a word
  backwards, with the order of the letters reversed, sends the descent `j` to the descent
  `n - 2 - j`.
* `TauCeti.comaj_descentSet_toDual_comp_rev`: the comajor index of the word read backwards, with
  the order of the letters reversed, is the major index of the word.
* `TauCeti.descentSet_toDual_comp`: reversing the order of the letters of an injective word
  replaces its descent set by the complementary set of positions, and its major index `m` by
  `C(n, 2) - m` (`TauCeti.maj_descentSet_toDual_comp`), and likewise its comajor index
  (`TauCeti.comaj_descentSet_toDual_comp`).
* `TauCeti.descentSet_comp_rev`: the descents of an injective word read backwards are the
  `n - 2 - j`, for the positions `j` that are not descents of the word. With positions counted from
  `1` this is `TauCeti.descentSubset_comp_rev`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.4 (descent
  sets and the major index), §1.7 (standardization) and §3.15 (reversing the order of the letters),
  and Volume 2, §7.23 (reading a word backwards, and the comajor index).
* AxiomMath/EnumerativeCombinatorics, `EnumerativeCombinatorics/Definitions.lean`, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Colin Defant, Apache-2.0): its `descentSet` counts
  positions from `1`, as `TauCeti.descentSubset` does, and its `imaj` is `Equiv.Perm.imaj`. The
  statements on `descentSubset` and on the major index follow
  `descentSet_subset_Icc` (`Permutation/CompatibleFunction.lean`),
  `descentSet_revPerm_mul_mul_revPerm`, `comaj_eq_maj_revPerm_mul_mul_revPerm`
  (`Permutation/DoubleEulerian.lean`), `descentSet_complPerm` and the first steps of
  `pOmegaMajPoly_complLabeling` (`PPartition/Reciprocity.lean`) there, all but the first of which
  are for permutations; here they are for words.
-/

public section

namespace TauCeti

variable {L : Type*} [LT L] [DecidableLT L]

/-- The **descent set** of a word `u : Fin n → L`: the positions `i`, counted from `0`, at which
the next letter is smaller, `u (i + 1) < u i`. -/
def descentSet {n : ℕ} (u : Fin n → L) : Finset ℕ :=
  {i ∈ Finset.range n | ∃ h : i + 1 < n, u ⟨i + 1, h⟩ < u ⟨i, by omega⟩}

/-- A position `i` is a descent of `u` exactly when `i + 1 < n` and `u (i + 1) < u i`. -/
@[simp]
theorem mem_descentSet {n : ℕ} {u : Fin n → L} {i : ℕ} :
    i ∈ descentSet u ↔ ∃ h : i + 1 < n, u ⟨i + 1, h⟩ < u ⟨i, by omega⟩ := by
  rw [descentSet, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  exact fun ⟨h, _⟩ => by omega

/-- A descent `i` of a word of length `n` satisfies `i + 1 < n`. -/
theorem lt_of_mem_descentSet {n : ℕ} {u : Fin n → L} {i : ℕ} (hi : i ∈ descentSet u) :
    i + 1 < n :=
  (mem_descentSet.mp hi).1

/-- A word of length at most `1` has no descents. -/
theorem descentSet_eq_empty_of_le_one {n : ℕ} (hn : n ≤ 1) (u : Fin n → L) : descentSet u = ∅ :=
  Finset.eq_empty_of_forall_notMem fun i hi => by
    have := lt_of_mem_descentSet hi
    omega

/-- A position `i` of a word `u` is a descent exactly when `u j < u i` for the next position
`j = i + 1`. -/
theorem mem_descentSet_iff_lt {n : ℕ} {u : Fin n → L} {i j : Fin n} (hij : (j : ℕ) = i + 1) :
    (i : ℕ) ∈ descentSet u ↔ u j < u i := by
  have hj : (⟨i + 1, hij ▸ j.isLt⟩ : Fin n) = j := Fin.ext hij.symm
  rw [mem_descentSet]
  exact ⟨fun ⟨_, h⟩ => by rwa [hj, Fin.eta] at h, fun h => ⟨hij ▸ j.isLt, by rwa [hj, Fin.eta]⟩⟩

/-- The descents of a word `u` of length `k + 1` are the steps from `i.castSucc` to `i.succ` at
which `u` decreases. -/
theorem mem_descentSet_iff_succ_lt {k : ℕ} {u : Fin (k + 1) → L} {i : Fin k} :
    (i : ℕ) ∈ descentSet u ↔ u i.succ < u i.castSucc :=
  mem_descentSet_iff_lt (i := i.castSucc) (j := i.succ) (by simp)

/-- Reindexing a word along an equality of lengths does not change its descent set. -/
@[simp]
theorem descentSet_comp_cast {m n : ℕ} (h : m = n) (u : Fin n → L) :
    descentSet (u ∘ Fin.cast h) = descentSet u := by
  subst h
  rfl

/-- The descents of a word of length `n` are among the positions `0, …, n - 2`. -/
theorem descentSet_subset_range {n : ℕ} (u : Fin n → L) :
    descentSet u ⊆ Finset.range (n - 1) := fun i hi => by
  have := lt_of_mem_descentSet hi
  exact Finset.mem_range.mpr (by omega)

/-- A word of length `n` has at most `n - 1` descents. -/
theorem card_descentSet_le {n : ℕ} (u : Fin n → L) : (descentSet u).card ≤ n - 1 := by
  simpa using Finset.card_le_card (descentSet_subset_range u)

/-- **Recognizing a descent set**: `D` is the descent set of a word `u` of length `k + 1` exactly
when it consists of steps `i < k`, and contains `i` just when `u` decreases from `i.castSucc` to
`i.succ`. For a concrete word both conditions are finite checks. -/
theorem descentSet_eq_iff {k : ℕ} {u : Fin (k + 1) → L} {D : Finset ℕ} :
    descentSet u = D ↔
      D ⊆ Finset.range k ∧ ∀ i : Fin k, (i : ℕ) ∈ D ↔ u i.succ < u i.castSucc := by
  refine ⟨?_, fun ⟨hD, h⟩ => Finset.ext fun i => ?_⟩
  · rintro rfl
    exact ⟨descentSet_subset_range u, fun _ => mem_descentSet_iff_succ_lt⟩
  · by_cases hi : i < k
    · exact (mem_descentSet_iff_succ_lt (i := ⟨i, hi⟩)).trans (h ⟨i, hi⟩).symm
    · exact iff_of_false (fun h' => hi (Nat.lt_of_succ_lt_succ (lt_of_mem_descentSet h')))
        fun h' => hi (Finset.mem_range.mp (hD h'))

/-- The descents of `u` are the elements of `{0, …, n - 2}` satisfying `p` exactly when, for
`i + 1 < n`, the position `i` is a descent of `u` if and only if `p i` holds. -/
theorem descentSet_eq_filter_iff {n : ℕ} {u : Fin n → L} {p : ℕ → Prop} [DecidablePred p] :
    descentSet u = {i ∈ Finset.range (n - 1) | p i} ↔
      ∀ i, i + 1 < n → (i ∈ descentSet u ↔ p i) := by
  simpa only [Finset.filter_mem_eq_of_subset (descentSet_subset_range u), Finset.mem_range,
    Nat.lt_sub_iff_add_lt] using
    Finset.filter_inj' (s := Finset.range (n - 1)) (p := (· ∈ descentSet u)) (q := p)

/-- A word has no descents exactly when it is weakly increasing. -/
@[simp]
theorem descentSet_eq_empty_iff {L : Type*} [LinearOrder L] {n : ℕ} {u : Fin n → L} :
    descentSet u = ∅ ↔ Monotone u := by
  rw [Fin.monotone_iff_le_mk_add_one, Finset.eq_empty_iff_forall_notMem]
  simp only [mem_descentSet, not_exists, not_lt]
  exact ⟨fun h i hi => h i hi, fun h i hi => h ⟨i, by omega⟩ hi⟩

/-- Relabelling the letters along a strictly monotone map `f` preserves the descent set of a
word. -/
theorem _root_.StrictMono.descentSet_comp {L L' : Type*} [LinearOrder L] [Preorder L']
    [DecidableLT L'] {n : ℕ} {f : L → L'} (hf : StrictMono f) (u : Fin n → L) :
    descentSet (f ∘ u) = descentSet u := by
  ext i
  simp only [mem_descentSet, Function.comp_apply, hf.lt_iff_lt]

/-- The descents of the first `k` letters of a word of length `k + l` are the descents `i` of the
word with `i + 1 < k`. -/
theorem mem_descentSet_comp_castAdd {k l : ℕ} {u : Fin (k + l) → L} {i : ℕ} :
    i ∈ descentSet (u ∘ Fin.castAdd l) ↔ i + 1 < k ∧ i ∈ descentSet u := by
  simp only [mem_descentSet, Function.comp_apply, Fin.castAdd_mk]
  exact ⟨fun ⟨h, hu⟩ => ⟨h, by omega, hu⟩, fun ⟨h, _, hu⟩ => ⟨h, hu⟩⟩

/-- The descents of the last `l` letters of a word `u` of length `k + l` are the `i` for which
`k + i` is a descent of `u`. -/
theorem mem_descentSet_comp_natAdd {k l : ℕ} {u : Fin (k + l) → L} {i : ℕ} :
    i ∈ descentSet (u ∘ Fin.natAdd k) ↔ k + i ∈ descentSet u := by
  simp [mem_descentSet, add_assoc]

/-- **Standardization preserves descents**: a word and its standardization have the same descent
set. -/
@[simp]
theorem descentSet_standardize {L : Type*} [LinearOrder L] {n : ℕ} (u : Fin n → L) :
    descentSet (Tuple.standardize u) = descentSet u := by
  ext i
  simp [Tuple.standardize_lt_standardize_iff, Prod.Lex.toLex_lt_toLex]

/-- The descent set of a word with its positions counted from `1`, a subset of `{1, …, n - 1}`:
the image of `descentSet u` under `i ↦ i + 1`. -/
def descentSubset {n : ℕ} (u : Fin n → L) : Finset ℕ :=
  (descentSet u).image (· + 1)

/-- `descentSubset u` is the image of `descentSet u` under `i ↦ i + 1`. -/
theorem descentSubset_def {n : ℕ} (u : Fin n → L) :
    descentSubset u = (descentSet u).image (· + 1) := by
  rfl

/-- Two words, possibly of different lengths and over different alphabets, have the same
`descentSubset` exactly when they have the same `descentSet`. -/
@[simp]
theorem descentSubset_eq_iff_descentSet_eq {L' : Type*} [LT L'] [DecidableLT L'] {m n : ℕ}
    {u : Fin m → L} {v : Fin n → L'} :
    descentSubset u = descentSubset v ↔ descentSet u = descentSet v := by
  rw [descentSubset_def, descentSubset_def, Finset.image_inj (add_left_injective 1)]

/-- The elements of `descentSubset u` are the `i + 1` for the descents `i` of `u`. -/
theorem mem_descentSubset {n : ℕ} {u : Fin n → L} {s : ℕ} :
    s ∈ descentSubset u ↔ ∃ i ∈ descentSet u, i + 1 = s := by
  rw [descentSubset_def, Finset.mem_image]

/-- `i + 1` lies in `descentSubset u` exactly when `i` is a descent of `u`. -/
@[simp]
theorem add_one_mem_descentSubset {n : ℕ} {u : Fin n → L} {i : ℕ} :
    i + 1 ∈ descentSubset u ↔ i ∈ descentSet u := by
  simp [mem_descentSubset]

/-- The elements of `descentSubset u` are positive. -/
@[simp]
theorem zero_notMem_descentSubset {n : ℕ} (u : Fin n → L) : 0 ∉ descentSubset u := by
  simp [mem_descentSubset]

/-- The descent positions, counted from `1`, of the first `k` letters of a word of length `k + l`
are the descent positions `s` of the word with `s < k`. -/
theorem mem_descentSubset_comp_castAdd {k l : ℕ} {u : Fin (k + l) → L} {s : ℕ} :
    s ∈ descentSubset (u ∘ Fin.castAdd l) ↔ s < k ∧ s ∈ descentSubset u := by
  cases s <;> simp [-mem_descentSet, mem_descentSet_comp_castAdd]

/-- The descent positions, counted from `1`, of the last `l` letters of a word `u` of length `k + l`
are the `s ≠ 0` for which `k + s` is a descent position of `u`. -/
theorem mem_descentSubset_comp_natAdd {k l : ℕ} {u : Fin (k + l) → L} {s : ℕ} :
    s ∈ descentSubset (u ∘ Fin.natAdd k) ↔ s ≠ 0 ∧ k + s ∈ descentSubset u := by
  cases s <;> simp [-mem_descentSet, mem_descentSet_comp_natAdd, ← add_assoc]

/-- A word has no descent positions, counted from `1`, exactly when it is weakly increasing. -/
@[simp]
theorem descentSubset_eq_empty_iff {L : Type*} [LinearOrder L] {n : ℕ} {u : Fin n → L} :
    descentSubset u = ∅ ↔ Monotone u := by
  rw [descentSubset_def, Finset.image_eq_empty, descentSet_eq_empty_iff]

/-- For a word `u` of length `n`, `descentSubset u` is a subset of `{1, …, n - 1}`. -/
theorem descentSubset_subset_Icc {n : ℕ} (u : Fin n → L) :
    descentSubset u ⊆ Finset.Icc 1 (n - 1) := fun s hs => by
  obtain ⟨i, hi, rfl⟩ := mem_descentSubset.mp hs
  have := lt_of_mem_descentSet hi
  exact Finset.mem_Icc.mpr (by omega)

/-- The descent positions of `u`, counted from `1`, are the elements of `{1, …, n - 1}` satisfying
`p` exactly when, for `i + 1 < n`, the position `i` is a descent of `u` if and only if `p (i + 1)`
holds. -/
theorem descentSubset_eq_filter_iff {n : ℕ} {u : Fin n → L} {p : ℕ → Prop} [DecidablePred p] :
    descentSubset u = {s ∈ Finset.Icc 1 (n - 1) | p s} ↔
      ∀ i, i + 1 < n → (i ∈ descentSet u ↔ p (i + 1)) := by
  refine ⟨fun h i hi => ?_, fun h => Finset.ext fun s => ?_⟩
  · rw [← add_one_mem_descentSubset, h, Finset.mem_filter, Finset.mem_Icc]
    exact and_iff_right (by omega)
  · rw [Finset.mem_filter, Finset.mem_Icc]
    cases s with
    | zero => simp
    | succ i =>
      rw [add_one_mem_descentSubset]
      refine ⟨fun hi => ?_, fun hi => (h i (by omega)).2 hi.2⟩
      have := lt_of_mem_descentSet hi
      exact ⟨by omega, (h i this).1 hi⟩

/-- `descentSubset u` has as many elements as `u` has descents. -/
@[simp]
theorem card_descentSubset {n : ℕ} (u : Fin n → L) :
    (descentSubset u).card = (descentSet u).card := by
  rw [descentSubset_def, Finset.card_image_of_injective _ (add_left_injective 1)]

/-- Reindexing a word along an equality of lengths does not change its descent set, with positions
counted from `1`. -/
@[simp]
theorem descentSubset_comp_cast {m n : ℕ} (h : m = n) (u : Fin n → L) :
    descentSubset (u ∘ Fin.cast h) = descentSubset u := by
  rw [descentSubset_def, descentSubset_def, descentSet_comp_cast]

/-- Relabelling the letters along a strictly monotone map `f` preserves the descent set of a word,
with positions counted from `1`. -/
theorem _root_.StrictMono.descentSubset_comp {L L' : Type*} [LinearOrder L] [Preorder L']
    [DecidableLT L'] {n : ℕ} {f : L → L'} (hf : StrictMono f) (u : Fin n → L) :
    descentSubset (f ∘ u) = descentSubset u := by
  rw [descentSubset_def, descentSubset_def, hf.descentSet_comp]

/-- A word and its standardization have the same descent set, with positions counted from `1`. -/
@[simp]
theorem descentSubset_standardize {L : Type*} [LinearOrder L] {n : ℕ} (u : Fin n → L) :
    descentSubset (Tuple.standardize u) = descentSubset u := by
  rw [descentSubset_def, descentSubset_def, descentSet_standardize]

/-- The **major index** of a set `D` of positions, counted from `0`: `maj(D) = ∑_(i ∈ D) (i + 1)`.
The major index of a word `u` is `maj (descentSet u)`. -/
def maj (D : Finset ℕ) : ℕ :=
  ∑ i ∈ D, (i + 1)

/-- The major index of `D` is `∑_(i ∈ D) (i + 1)`. -/
theorem maj_def (D : Finset ℕ) : maj D = ∑ i ∈ D, (i + 1) := by
  rfl

/-- The major index of a word is the sum of its descent positions counted from `1`. -/
theorem sum_descentSubset {n : ℕ} (u : Fin n → L) :
    ∑ s ∈ descentSubset u, s = maj (descentSet u) := by
  rw [descentSubset_def, maj_def, Finset.sum_image (add_left_injective 1).injOn]

/-- The **comajor index** of a set `D` of positions, counted from `0`, in a word of length `n`:
`comaj(D) = ∑_(i ∈ D) (n - 1 - i)`. The comajor index of a word `u` is `comaj (descentSet u) n`. -/
def comaj (D : Finset ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ D, (n - 1 - i)

/-- The comajor index of `D` in a word of length `n` is `∑_(i ∈ D) (n - 1 - i)`. -/
theorem comaj_def (D : Finset ℕ) (n : ℕ) : comaj D n = ∑ i ∈ D, (n - 1 - i) := by
  rfl

/-- **The comajor index by double counting**: the numbers of positions of `D` before `i`, summed
over the positions `i` of a word of length `n`, add up to `comaj D n`, since a position `k` lies
before `n - 1 - k` others. -/
theorem _root_.Finset.sum_card_filter_lt_eq_comaj (D : Finset ℕ) (n : ℕ) :
    ∑ i : Fin n, (D.filter (· < (i : ℕ))).card = comaj D n := by
  simp only [Finset.card_filter, comaj_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => if k < i then 1 else 0), ← Finset.card_filter]
  have : (Finset.range n).filter (k < ·) = Finset.Ioo k n := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]
    omega
  rw [this, Nat.card_Ioo]
  omega

/-- The comajor index of a word of length `n` is the sum of `n - s` over its descent positions `s`
counted from `1`. -/
theorem sum_sub_descentSubset {n : ℕ} (u : Fin n → L) :
    ∑ s ∈ descentSubset u, (n - s) = comaj (descentSet u) n := by
  rw [descentSubset_def, comaj_def, Finset.sum_image (add_left_injective 1).injOn]
  exact Finset.sum_congr rfl fun i _ => by omega

/-- The major and comajor indices of a set `D` of positions in a word of length `n` add up to
`n |D|`. -/
theorem maj_add_comaj {D : Finset ℕ} {n : ℕ} (hD : ∀ i ∈ D, i < n) :
    maj D + comaj D n = n * D.card := by
  rw [maj_def, comaj_def, ← Finset.sum_add_distrib, mul_comm]
  exact Finset.sum_const_nat fun i hi => by have := hD i hi; omega

/-- **The major indices of complementary sets of positions** in `{0, …, n - 2}` add up to
`n (n - 1) / 2`. -/
theorem maj_add_maj_sdiff {D : Finset ℕ} {n : ℕ} (hD : D ⊆ Finset.range (n - 1)) :
    maj D + maj (Finset.range (n - 1) \ D) = n * (n - 1) / 2 := by
  rw [maj_def, maj_def, add_comm, Finset.sum_sdiff hD, ← Finset.sum_range_id]
  cases n with
  | zero => rfl
  | succ n => rw [Finset.sum_range_succ', add_zero, Nat.add_sub_cancel]

/-- The major index of a set of positions in `{0, …, n - 2}` is at most `C(n, 2)`. -/
theorem maj_le_choose_two {D : Finset ℕ} {n : ℕ} (hD : D ⊆ Finset.range (n - 1)) :
    maj D ≤ n.choose 2 := by
  rw [Nat.choose_two_right, ← maj_add_maj_sdiff hD]
  exact Nat.le_add_right _ _

/-- The major index of a word of length `n` is at most `C(n, 2)`. -/
theorem maj_descentSet_le_choose_two {n : ℕ} (u : Fin n → L) :
    maj (descentSet u) ≤ n.choose 2 :=
  maj_le_choose_two (descentSet_subset_range u)

/-- The **inverse major index** `imaj(σ) = maj(σ⁻¹)` of a permutation `σ` of `Fin n`: the major
index of the word of the inverse permutation. -/
def _root_.Equiv.Perm.imaj {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  maj (descentSet ⇑σ⁻¹)

/-- The inverse major index of `σ` is the major index of the word of `σ⁻¹`. -/
theorem _root_.Equiv.Perm.imaj_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.imaj = maj (descentSet ⇑σ⁻¹) :=
  (rfl)

/-- The inverse major index of `σ⁻¹` is the major index of the word of `σ`. -/
@[simp]
theorem _root_.Equiv.Perm.imaj_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ⁻¹.imaj = maj (descentSet σ) := by
  rw [Equiv.Perm.imaj_def, inv_inv]

/-- The inverse major index of a permutation of `Fin n` is at most `C(n, 2)`. -/
theorem _root_.Equiv.Perm.imaj_le_choose_two {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.imaj ≤ n.choose 2 :=
  maj_descentSet_le_choose_two ⇑σ⁻¹

/-- **The comajor indices of complementary sets of positions**, in a word of length `n`, add up to
`n (n - 1) / 2`: for every finite set `D`, the comajor indices of `D` and of its complement in
`{0, …, n - 2}` do. The elements `i ≥ n - 1` of `D` contribute `n - 1 - i = 0`. -/
theorem _root_.Finset.comaj_add_comaj_sdiff (D : Finset ℕ) (n : ℕ) :
    comaj D n + comaj (Finset.range (n - 1) \ D) n = n * (n - 1) / 2 := by
  rw [comaj_def, comaj_def, ← Finset.sum_union Finset.disjoint_sdiff,
    Finset.union_sdiff_self_eq_union, ← Finset.sum_range_id,
    ← Finset.sum_range_reflect (fun i => i)]
  -- The two sets of positions differ only where the summand `n - 1 - i` vanishes.
  exact Finset.sum_congr_of_eq_on_inter (by grind) (by grind) fun _ _ _ => rfl

/-- The comajor index of a set of positions in a word of length `n` is at most `C(n, 2)`. -/
theorem _root_.Finset.comaj_le_choose_two (D : Finset ℕ) (n : ℕ) : comaj D n ≤ n.choose 2 := by
  rw [Nat.choose_two_right, ← D.comaj_add_comaj_sdiff n]
  exact Nat.le_add_right _ _

/-- **Reading a word backwards, with the order of the letters reversed, mirrors its descents**:
for `i + j + 2 = n`, the position `i` is a descent of the word `u (n - 1), …, u 0`, compared in the
reversed order of the letters, exactly when the position `j` is a descent of `u`. -/
theorem mem_descentSet_toDual_comp_rev {n : ℕ} (u : Fin n → L) {i j : ℕ} (hij : i + j + 2 = n) :
    i ∈ descentSet (OrderDual.toDual ∘ u ∘ Fin.rev) ↔ j ∈ descentSet u := by
  have hi : Fin.rev (⟨i + 1, by omega⟩ : Fin n) = ⟨j, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  have hj : Fin.rev (⟨i, by omega⟩ : Fin n) = ⟨j + 1, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  simp only [mem_descentSet, Function.comp_apply, OrderDual.toDual_lt_toDual, hi, hj]
  exact ⟨fun ⟨_, h⟩ => ⟨by omega, h⟩, fun ⟨_, h⟩ => ⟨by omega, h⟩⟩

/-- Reading a word of length `n` backwards, with the order of the letters reversed, replaces its
descents `j` by `n - 2 - j`. -/
theorem descentSet_toDual_comp_rev {n : ℕ} (u : Fin n → L) :
    descentSet (OrderDual.toDual ∘ u ∘ Fin.rev) = (descentSet u).image (n - 2 - ·) := by
  ext i
  rw [Finset.mem_image]
  constructor
  · intro hi
    have := lt_of_mem_descentSet hi
    exact ⟨n - 2 - i, (mem_descentSet_toDual_comp_rev u (by omega)).mp hi, by omega⟩
  · rintro ⟨j, hj, rfl⟩
    have := lt_of_mem_descentSet hj
    exact (mem_descentSet_toDual_comp_rev u (by omega)).mpr hj

/-- Reading a word of length `n` backwards, with the order of the letters reversed, replaces its
descent positions `s`, counted from `1`, by `n - s`. -/
theorem descentSubset_toDual_comp_rev {n : ℕ} (u : Fin n → L) :
    descentSubset (OrderDual.toDual ∘ u ∘ Fin.rev) = (descentSubset u).image (n - ·) := by
  simp only [descentSubset_def, descentSet_toDual_comp_rev, Finset.image_image]
  refine Finset.image_congr fun j hj => ?_
  have := lt_of_mem_descentSet hj
  simp only [Function.comp_apply]
  omega

/-- **Mirroring a set of positions exchanges its major and comajor indices**: for a set `D` of
positions in `{0, …, n - 2}`, the comajor index of `{n - 2 - i : i ∈ D}` in a word of length `n` is
the major index of `D`. -/
theorem comaj_image_sub {D : Finset ℕ} {n : ℕ} (hD : D ⊆ Finset.range (n - 1)) :
    comaj (D.image (n - 2 - ·)) n = maj D := by
  rw [comaj_def, maj_def, Finset.sum_image fun i hi j hj hij => ?_]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.mp (hD hj)
    omega
  · have := Finset.mem_range.mp (hD hi)
    have := Finset.mem_range.mp (hD hj)
    omega

/-- **Reading a word backwards exchanges the major and comajor indices**: the comajor index of the
word `u (n - 1), …, u 0`, compared in the reversed order of the letters, is the major index of
`u`. -/
theorem comaj_descentSet_toDual_comp_rev {n : ℕ} (u : Fin n → L) :
    comaj (descentSet (OrderDual.toDual ∘ u ∘ Fin.rev)) n = maj (descentSet u) := by
  rw [descentSet_toDual_comp_rev, comaj_image_sub (descentSet_subset_range u)]

/-- **Reversing the order of the letters of an injective word exchanges its descents and its
ascents**: the descent set of `u`, compared in the reversed order of the letters, is the
complement of the descent set of `u` in the positions `{0, …, n - 2}`. -/
theorem descentSet_toDual_comp {L' : Type*} [LinearOrder L'] {n : ℕ} {u : Fin n → L'}
    (hu : Function.Injective u) :
    descentSet (OrderDual.toDual ∘ u) = Finset.range (n - 1) \ descentSet u := by
  ext i
  simp only [mem_descentSet, Function.comp_apply, OrderDual.toDual_lt_toDual, Finset.mem_sdiff,
    Finset.mem_range, not_exists, not_lt]
  refine ⟨fun ⟨_, hlt⟩ => ⟨by omega, fun _ => hlt.le⟩, fun ⟨_, hle⟩ => ⟨by omega, ?_⟩⟩
  exact (hle (by omega)).lt_of_ne (hu.ne (Fin.ne_of_val_ne (by simp)))

/-- Reversing the order of the letters of an injective word of length `n` replaces its descent
positions, counted from `1`, by the complementary subset of `{1, …, n - 1}`. -/
theorem descentSubset_toDual_comp {L' : Type*} [LinearOrder L'] {n : ℕ} {u : Fin n → L'}
    (hu : Function.Injective u) :
    descentSubset (OrderDual.toDual ∘ u) = Finset.Icc 1 (n - 1) \ descentSubset u := by
  ext s
  cases s with
  | zero => simp
  | succ i => simp [-mem_descentSet, descentSet_toDual_comp hu]

/-- Reversing the order of the letters of an injective word of length `n` replaces its major index
`m` by `C(n, 2) - m`. -/
theorem maj_descentSet_toDual_comp {L' : Type*} [LinearOrder L'] {n : ℕ} {u : Fin n → L'}
    (hu : Function.Injective u) :
    maj (descentSet (OrderDual.toDual ∘ u)) = n.choose 2 - maj (descentSet u) := by
  rw [descentSet_toDual_comp hu, Nat.choose_two_right,
    ← maj_add_maj_sdiff (descentSet_subset_range u), Nat.add_sub_cancel_left]

/-- Reversing the order of the letters of an injective word of length `n` replaces its comajor
index `m` by `C(n, 2) - m`. -/
theorem comaj_descentSet_toDual_comp {L' : Type*} [LinearOrder L'] {n : ℕ} {u : Fin n → L'}
    (hu : Function.Injective u) :
    comaj (descentSet (OrderDual.toDual ∘ u)) n = n.choose 2 - comaj (descentSet u) n := by
  rw [descentSet_toDual_comp hu, Nat.choose_two_right,
    ← (descentSet u).comaj_add_comaj_sdiff n, Nat.add_sub_cancel_left]

/-- **Reading an injective word backwards** sends the positions that are not descents to the
descents: the descents of `u (n - 1), …, u 0` are the `n - 2 - j`, for the positions
`j` in `{0, …, n - 2}` that are not descents of `u`. -/
theorem descentSet_comp_rev {L' : Type*} [LinearOrder L'] {n : ℕ} {u : Fin n → L'}
    (hu : Function.Injective u) :
    descentSet (u ∘ Fin.rev) = (Finset.range (n - 1) \ descentSet u).image (n - 2 - ·) := by
  -- Reversing the order of the letters twice changes no comparison.
  have h := (OrderIso.dualDual L').strictMono.descentSet_comp (u ∘ Fin.rev)
  rw [OrderIso.coe_dualDual] at h
  rw [← h, ← descentSet_toDual_comp hu, ← descentSet_toDual_comp_rev]
  simp only [Function.comp_assoc]

/-- Reading an injective word of length `n` backwards sends the elements `s` of `{1, …, n - 1}` that
are not descent positions, counted from `1`, to the descent positions `n - s`. -/
theorem descentSubset_comp_rev {L' : Type*} [LinearOrder L'] {n : ℕ} {u : Fin n → L'}
    (hu : Function.Injective u) :
    descentSubset (u ∘ Fin.rev) = (Finset.Icc 1 (n - 1) \ descentSubset u).image (n - ·) := by
  -- Reversing the order of the letters twice changes no comparison.
  have h := (OrderIso.dualDual L').strictMono.descentSubset_comp (u ∘ Fin.rev)
  rw [OrderIso.coe_dualDual] at h
  rw [← h, ← descentSubset_toDual_comp hu, ← descentSubset_toDual_comp_rev]
  simp only [Function.comp_assoc]

end TauCeti
