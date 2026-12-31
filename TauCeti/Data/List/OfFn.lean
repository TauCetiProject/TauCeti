/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Take
import TauCeti.Data.Fin.Tuple.Basic
import Mathlib.Data.List.FinRange

/-!
# Letter counts, block indexing, duplicates, and permutations in `List.ofFn`

The number of occurrences of a letter `s` among the first `j` letters of the word
`f 0, …, f (k - 1)` is the number of positions `a < j` with `f a = s`
(`List.count_take_ofFn`). This is the occurrence-count form of `List.sum_take_ofFn`.

The lemma `List.take_succ_ofFn` extends a prefix by the next entry, and
`List.count_take_succ_ofFn` is the resulting recurrence for letter counts. For consecutive blocks
of possibly different lengths, `List.val_finSigmaFinEquiv_eq_sum_take_ofFn` computes the index
of an entry as the sum of the preceding block lengths plus its offset in the current block.
Then `List.getElem?_flatten_ofFn` reads that entry in the flattened list.

The concatenation `List.ofFn f ++ List.ofFn g` of the lists of two tuples has no duplicates if and
only if the map `Sum.elim f g` out of the sum of their index types is injective
(`List.nodup_ofFn_append_ofFn`), and similarly for three tuples
(`List.nodup_ofFn_append_ofFn_append_ofFn`). Inserting an element via `Fin.insertNth` yields a
permutation of `a :: List.ofFn f` (`List.ofFn_insertNth_perm`). The first `m` elements of
`Fin (m + n)` followed by the last `n` are all of them in order
(`List.ofFn_castAdd_append_ofFn_natAdd`).

The list operation `List.contractNth l op`, which combines the entries `l` and `l + 1` of a list
with `op`, is the list analogue of `Fin.contractNth`: `List.ofFn (Fin.contractNth l op a)` is
`List.contractNth l op (List.ofFn a)` (`List.ofFn_contractNth`). Contracting shortens the list by
one when it has an entry `l + 1` (`List.length_contractNth_of_lt`) and leaves it unchanged
otherwise (`List.contractNth_of_length_le`).

Updating a tuple at `i` replaces the entry `i` of its list, keeping the entries before and after
it (`List.ofFn_update`), and removing the entry `i` of a tuple erases it from the list
(`List.eraseIdx_ofFn`).
Indexing `List.ofFn v` from any starting index pairs each entry with its shifted position
(`List.zipIdx_ofFn`).

A list `w` is the word `ω 0, …, ω (w.length - 1)` of a sequence `ω` exactly when it is a prefix of
the word `ω 0, …, ω (n - 1)` for any `n ≥ w.length`
(`List.ofFn_eq_iff_prefix_ofFn`). In particular the words of the first `m` and of the first `n ≥ m`
terms of `ω` are comparable (`List.ofFn_prefix_ofFn`).

Every list of length `n` is the list of a tuple on `Fin n` (`List.exists_ofFn_eq`). Pairing a list
`w` with the list of a tuple `s` on `Fin w.length` lists the pairs `(w.get k, s k)`
(`List.zip_ofFn_eq_map_finRange`).

Any predicate on lists that holds at `[]` and is closed under some one-element extension holds
along all finite prefixes of some infinite sequence (`List.exists_forall_ofFn`).
-/

public section

open Finset

namespace List

/-- The number of occurrences of `s` among the first `j` letters of `List.ofFn f` is the number of
positions before `j` at which `f` takes the value `s`. -/
theorem count_take_ofFn {α : Type*} [DecidableEq α] {k : ℕ} (f : Fin k → α) (s : α) (j : ℕ) :
    ((ofFn f).take j).count s = #{a : Fin k | (a : ℕ) < j ∧ f a = s} := by
  induction j with
  | zero => simp
  | succ j ih =>
    -- Split off the position `j` from the positions before `j + 1`.
    simp_rw [Nat.lt_succ_iff_lt_or_eq, or_and_right, filter_or]
    rw [card_union_of_disjoint (disjoint_filter.mpr fun a _ h h' => by omega), ← ih,
      take_add_one, count_append, List.getElem?_ofFn]
    congr 1
    by_cases hj : j < k
    · have hfilt : ({a : Fin k | (a : ℕ) = j ∧ f a = s} : Finset (Fin k)) =
          ({⟨j, hj⟩} : Finset (Fin k)).filter (f · = s) := by
        ext a
        simp [Fin.ext_iff]
      rw [hfilt, Finset.filter_singleton]
      split_ifs with hs <;> simp [hs]
    · rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr fun a _ ⟨h, _⟩ => hj (h ▸ a.isLt))]
      simp [hj]

variable {α : Type*} {l m n : ℕ}

/-- Every list of length `n` is the list of the values of a tuple on `Fin n`. -/
theorem exists_ofFn_eq {w : List α} (hw : w.length = n) : ∃ f : Fin n → α, ofFn f = w :=
  hw ▸ ⟨w.get, ofFn_get w⟩

/-- Pairing a list `w` with the values of a tuple of the same length lists the pairs
`(w.get k, s k)` for the positions `k` of `w`. -/
theorem zip_ofFn_eq_map_finRange {β : Type*} (w : List α) (s : Fin w.length → β) :
    w.zip (ofFn s) = (finRange w.length).map fun k ↦ (w.get k, s k) :=
  ext_getElem (by simp) fun i h₁ h₂ ↦ by simp

/-- If all values of a tuple `s` satisfy `P`, then so do the second entries of all pairs in the
pairing of a list with the values of `s`. -/
theorem forall_mem_zip_ofFn {β : Type*} {P : β → Prop} (w : List α) {s : Fin n → β}
    (hs : ∀ i, P (s i)) : ∀ p ∈ w.zip (ofFn s), P p.2 :=
  fun _ hp ↦ forall_mem_ofFn_iff.2 hs _ (of_mem_zip hp).2

/-- The prefix of `List.ofFn f` through position `i` ends in `f i`. -/
theorem take_succ_ofFn (f : Fin n → α) (i : Fin n) :
    (ofFn f).take (i.val + 1) = (ofFn f).take i.val ++ [f i] := by
  simp [take_add_one]

/-- Lengthening a prefix of `List.ofFn f` by the letter `f i` raises the number of occurrences of
`f i` by one and leaves the numbers of occurrences of the other letters unchanged. -/
theorem count_take_succ_ofFn [DecidableEq α] (f : Fin n → α) (i : Fin n) (s : α) :
    ((ofFn f).take (i.val + 1)).count s =
      ((ofFn f).take i.val).count s + if f i = s then 1 else 0 := by
  simp [take_succ_ofFn, count_singleton]

/-- The index of a block entry is the total length of the preceding blocks plus its offset. -/
theorem val_finSigmaFinEquiv_eq_sum_take_ofFn {k : Fin n → ℕ} (i : Fin n) (j : Fin (k i)) :
    (finSigmaFinEquiv (n := k) ⟨i, j⟩).val = ((ofFn k).take i).sum + j := by
  simp only [← Fin.ofFn_take_eq_take_ofFn i.isLt.le, sum_ofFn, finSigmaFinEquiv_apply, Fin.take]

/-- Read position `j` of block `i` in the concatenation of a family of tuples.
The block lengths may vary and empty blocks contribute no positions. -/
theorem getElem?_flatten_ofFn {k : Fin n → ℕ} (g : ∀ i, Fin (k i) → α)
    (i : Fin n) (j : Fin (k i)) :
    (ofFn fun p ↦ ofFn (g p)).flatten[(finSigmaFinEquiv (n := k) ⟨i, j⟩).val]? =
      some (g i j) := by
  set L := ofFn fun p ↦ ofFn (g p)
  have idx : (finSigmaFinEquiv (n := k) ⟨i, j⟩).val = ((L.map length).take i).sum + j := by
    simpa only [L, map_ofFn, Function.comp_def, length_ofFn] using
      val_finSigmaFinEquiv_eq_sum_take_ofFn i j
  have hi : i.val < L.length := by simp [L]
  simp only [idx, ← getElem?_drop, drop_sum_flatten, drop_eq_getElem_cons hi]
  simp [L, getElem?_append]

/-- Reversing the list of a tuple reads the tuple in reverse index order. -/
theorem reverse_ofFn (f : Fin n → α) : (ofFn f).reverse = ofFn (f ∘ Fin.rev) := by
  apply ext_getElem (by simp)
  intro i hi hj
  simp [getElem_reverse, Fin.rev, Nat.sub_sub, Nat.add_comm]

/-- The concatenation of the lists of two tuples `f` and `g` has no duplicates if and only if the
map `Sum.elim f g` is injective. -/
theorem nodup_ofFn_append_ofFn {f : Fin m → α} {g : Fin n → α} :
    (ofFn f ++ ofFn g).Nodup ↔ Function.Injective (Sum.elim f g) := by
  rw [← ofFn_fin_append, nodup_ofFn, Fin.append_injective_iff, Sum.elim_injective]

/-- The concatenation of the lists of three tuples `f`, `g` and `h` has no duplicates if and only
if the map `Sum.elim (Sum.elim f g) h` is injective. -/
theorem nodup_ofFn_append_ofFn_append_ofFn {f : Fin l → α} {g : Fin m → α} {h : Fin n → α} :
    (ofFn f ++ ofFn g ++ ofFn h).Nodup ↔ Function.Injective (Sum.elim (Sum.elim f g) h) := by
  rw [nodup_append, nodup_ofFn_append_ofFn, nodup_ofFn, Sum.elim_injective]
  simp [mem_ofFn, Sum.forall, or_imp, forall_and]

/-- The first `m` elements of `Fin (m + n)` followed by the last `n` elements list all of
`Fin (m + n)` in order. -/
theorem ofFn_castAdd_append_ofFn_natAdd :
    ofFn (Fin.castAdd n) ++ ofFn (Fin.natAdd m) = finRange (m + n) := by
  rw [← ofFn_id, ofFn_add]
  rfl

/-- Inserting `a` at any position `p` of `f : Fin j → α` via `Fin.insertNth` yields a permutation
of `a :: List.ofFn f`. -/
theorem ofFn_insertNth_perm :
    ∀ {j : ℕ} (p : Fin (j + 1)) (a : α) (f : Fin j → α),
      (ofFn (p.insertNth a f)).Perm (a :: ofFn f)
  | 0, p, _, _ => p.cases (by simp) fun i => i.elim0
  | _ + 1, p, a, f => p.cases (by simp) fun q => by
      conv_lhs => rw [← Fin.cons_self_tail f, Fin.insertNth_succ_cons, ofFn_succ]
      conv_rhs => rw [← Fin.cons_self_tail f, ofFn_succ]
      simpa only [Fin.cons_zero, Fin.cons_succ] using
        ((ofFn_insertNth_perm q a (Fin.tail f)).cons (f 0)).trans (Perm.swap a (f 0) _)

/-- Move the entry at `i` to the front of the list of entries of a tuple, leaving the other
entries in their original order. -/
theorem ofFn_perm_cons_succAbove {n : ℕ} (f : Fin (n + 1) → α) (i : Fin (n + 1)) :
    (ofFn f).Perm (f i :: ofFn (f ∘ i.succAbove)) := by
  have h : i.insertNth (f i) (f ∘ i.succAbove) = f := Fin.insertNth_eq_iff.mpr ⟨rfl, rfl⟩
  simpa only [h] using ofFn_insertNth_perm i (f i) (f ∘ i.succAbove)

/-- Combine the entries `l` and `l + 1` of a list with `op`, leaving the list unchanged when it has
no entry `l + 1`. This is the list analogue of `Fin.contractNth`. -/
def contractNth : ℕ → (α → α → α) → List α → List α
  | 0, op, x :: y :: L => op x y :: L
  | l + 1, op, x :: L => x :: contractNth l op L
  | _, _, L => L

/-- Contracting at position `0` combines the first two entries. -/
@[simp]
theorem contractNth_zero_cons_cons (op : α → α → α) (x y : α) (L : List α) :
    contractNth 0 op (x :: y :: L) = op x y :: L := by
  rw [contractNth]

/-- Contracting at position `l + 1` keeps the first entry and contracts the tail at `l`. -/
@[simp]
theorem contractNth_succ_cons (l : ℕ) (op : α → α → α) (x : α) (L : List α) :
    contractNth (l + 1) op (x :: L) = x :: contractNth l op L := by
  rw [contractNth]

/-- Contracting the empty list gives the empty list. -/
@[simp]
theorem contractNth_nil (l : ℕ) (op : α → α → α) : contractNth l op [] = [] := by
  cases l <;> simp [contractNth]

/-- Contracting a list of length one leaves it unchanged. -/
@[simp]
theorem contractNth_singleton (l : ℕ) (op : α → α → α) (x : α) : contractNth l op [x] = [x] := by
  cases l <;> simp [contractNth]

/-- Contracting two entries of a nonempty list leaves it nonempty. -/
theorem contractNth_cons_ne_nil (l : ℕ) (op : α → α → α) (x : α) (L : List α) :
    contractNth l op (x :: L) ≠ [] := by
  cases l <;> cases L <;> simp

/-- Contracting at a position `l` with no entry `l + 1` leaves the list unchanged. -/
theorem contractNth_of_length_le {l : ℕ} {L : List α} (op : α → α → α) (h : L.length ≤ l + 1) :
    contractNth l op L = L := by
  induction L generalizing l with
  | nil => simp
  | cons x L ih =>
    cases l with
    | zero => cases L <;> simp_all
    | succ l => simp [ih (l := l) (by simpa using h)]

/-- Contracting at a position `l` with an entry `l + 1` shortens the list by one. -/
theorem length_contractNth_of_lt {l : ℕ} {L : List α} (op : α → α → α) (h : l + 1 < L.length) :
    (contractNth l op L).length = L.length - 1 := by
  induction L generalizing l with
  | nil => simp at h
  | cons x L ih =>
    cases l with
    | zero =>
      cases L with
      | nil => simp at h
      | cons y L => simp
    | succ l =>
      simp only [contractNth_succ_cons, length_cons]
      rw [ih (by simpa using h)]
      simp only [length_cons] at h
      omega

/-- The list of entries of `Fin.contractNth l op a` is `List.contractNth l op` of the list of
entries of `a`. -/
theorem ofFn_contractNth {n : ℕ} (op : α → α → α) (a : Fin (n + 1) → α) (l : Fin n) :
    ofFn (Fin.contractNth l.castSucc op a) = contractNth l op (ofFn a) := by
  induction n with
  | zero => exact l.elim0
  | succ n ih =>
    cases l using Fin.cases with
    | zero =>
      rw [ofFn_succ, ofFn_succ (f := a), ofFn_succ (f := fun i ↦ a i.succ)]
      simp [Fin.contractNth]
    | succ l =>
      rw [ofFn_succ, ofFn_succ (f := a), Fin.val_succ, contractNth_succ_cons, ← ih]
      congr 2
      rw [← Fin.succ_castSucc]
      exact Fin.tail_contractNth_succ _ l.castSucc a

/-- Contracting two adjacent entries inside a prefix leaves the following suffix unchanged. -/
theorem contractNth_append_of_lt {α : Type*} (op : α → α → α) {U : List α} (V : List α)
    {j : ℕ} (hj : j + 1 < U.length) :
    contractNth j op (U ++ V) = contractNth j op U ++ V := by
  induction U generalizing j with
  | nil => simp at hj
  | cons x U ih =>
    cases U with
    | nil => simp at hj
    | cons y U =>
      cases j with
      | zero => simp
      | succ j =>
        have hj' : j + 1 < (y :: U).length := by
          simp only [List.length_cons] at hj ⊢
          omega
        rw [List.cons_append, contractNth_succ_cons, contractNth_succ_cons, ih hj',
          List.cons_append]

/-- Contracting after a prefix is contracting inside the suffix. -/
theorem contractNth_append_length_add {α : Type*} (op : α → α → α) (U V : List α) (j : ℕ) :
    contractNth (U.length + j) op (U ++ V) = U ++ contractNth j op V := by
  induction U with
  | nil => simp
  | cons x U ih =>
    simp only [List.length_cons, List.cons_append]
    rw [Nat.succ_add, contractNth_succ_cons, ih]

/-- Replacing two adjacent entries of a list by their product does not change the product of the
whole list. -/
@[simp]
theorem prod_contractNth {M : Type*} [Monoid M] (j : ℕ) (L : List M) :
    (contractNth j (· * ·) L).prod = L.prod := by
  induction L generalizing j with
  | nil => simp
  | cons x L ih =>
    cases L with
    | nil => simp
    | cons y L =>
      cases j with
      | zero => simp [mul_assoc]
      | succ j => simp [ih]

/-- Updating a tuple at `i` replaces the entry `i` of its list, keeping the first `i` entries and
the entries after `i`. -/
theorem ofFn_update {α : Type*} {n : ℕ} (f : Fin n → α) (i : Fin n) (a : α) :
    ofFn (Function.update f i a) = (ofFn f).take i ++ a :: (ofFn f).drop (i + 1) := by
  rw [ofFn_eq_map, (nodup_finRange n).map_update]
  simp [set_eq_take_append_cons_drop, ofFn_eq_map]

/-- A list `w` equals `[ω 0, …, ω (w.length - 1)]` exactly when it is a prefix of
`[ω 0, …, ω (n - 1)]`, for any `n ≥ w.length`. -/
theorem ofFn_eq_iff_prefix_ofFn {w : List α} (ω : ℕ → α) (hn : w.length ≤ n) :
    ofFn (fun k : Fin w.length ↦ ω k) = w ↔ w <+: ofFn fun k : Fin n ↦ ω k := by
  refine ⟨fun hw ↦ prefix_iff_eq_take.2 ?_, fun h ↦ ?_⟩
  · conv_lhs => rw [← hw]
    exact ext_getElem (by simp [hn]) fun i _ _ ↦ by simp
  · exact ext_getElem (by simp) fun i _ hi ↦ by simp [h.getElem hi]

/-- The word of the first `m` terms of a sequence is a prefix of the word of its first `n ≥ m`
terms. -/
theorem ofFn_prefix_ofFn (ω : ℕ → α) {m n : ℕ} (hmn : m ≤ n) :
    (ofFn fun k : Fin m ↦ ω k) <+: ofFn fun k : Fin n ↦ ω k :=
  (ofFn_eq_iff_prefix_ofFn ω (by simpa using hmn)).1 (ext_getElem (by simp) (by simp))

/-- Indexing a tuple list from `start` pairs each entry with its position shifted by `start`. -/
theorem zipIdx_ofFn {α : Type*} {n : ℕ} (v : Fin n → α) (start : ℕ) :
    (ofFn v).zipIdx start = ofFn fun i ↦ (v i, start + i.val) := by
  apply ext_getElem
  · simp
  · intro i hi hj
    simp [getElem_zipIdx]

/-- Erasing the entry `i` of the list of a tuple gives the list of the tuple with the entry `i`
removed. -/
theorem eraseIdx_ofFn {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) (i : Fin (n + 1)) :
    (ofFn f).eraseIdx i = ofFn fun j ↦ f (i.succAbove j) := by
  refine ext_getElem (by rw [length_eraseIdx_of_lt (by simp), length_ofFn,
    length_ofFn, Nat.add_sub_cancel]) fun j h₁ h₂ ↦ ?_
  rw [getElem_eraseIdx]
  simp only [List.getElem_ofFn, Fin.succAbove, Fin.lt_def]
  split_ifs <;> simp_all

/-- If a predicate `P` on lists holds on `[]` and every list satisfying `P` has a one-element
extension satisfying `P`, then there is an infinite sequence whose finite prefixes all satisfy
`P`. -/
theorem exists_forall_ofFn {P : List α → Prop} (h0 : P [])
    (hstep : ∀ s : List α, P s → ∃ a : α, P (s ++ [a])) :
    ∃ y : ℕ → α, ∀ n : ℕ, P (ofFn fun i : Fin n ↦ y i) := by
  let seq : ℕ → {s : List α // P s} :=
    Nat.rec ⟨[], h0⟩ fun _ cur ↦
      ⟨cur.val ++ [(hstep cur.val cur.property).choose],
        (hstep cur.val cur.property).choose_spec⟩
  let y : ℕ → α := fun n ↦ (hstep (seq n).val (seq n).property).choose
  have hval (n : ℕ) : (seq n).val = ofFn fun i : Fin n ↦ y i := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hsucc : (seq (n + 1)).val = (seq n).val ++ [y n] := rfl
      rw [hsucc, ih, ofFn_succ', concat_eq_append]
  exact ⟨y, fun n ↦ hval n ▸ (seq n).property⟩

end List
