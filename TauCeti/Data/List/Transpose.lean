/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Sort
import all Batteries.Data.List.Basic
import Mathlib.Data.List.Pairwise
import TauCeti.Data.List.GetD

/-!
# The transpose of a list of lists

`List.transpose` exchanges the rows and the columns of a list of rows: row `j` of the transpose
consists of the entries in column `j`, from top to bottom, the rows with no entry in column `j`
being skipped (`List.getD_transpose`). This file contains its first properties.

When the row lengths weakly decrease, as in the rows of a tableau, no row is skipped before one that
has an entry in column `j`. So the entry in row `j` and column `i` of the transpose is the one in
row `i` and column `j` (`List.getElem?_getD_transpose`), which determines the row lengths of the
transpose (`List.lt_length_getD_transpose_iff`), and transposing twice gives back the rows, if none
of them is empty (`List.transpose_transpose`).

## References

* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. The following theorems of namespace
  `EnumerativeCombinatorics` in `EnumerativeCombinatorics/YoungTableau/DistinctTableau.lean` are
  adapted here from natural entries to entries of any type: `transpose_nil`, `transpose_cons`,
  `getElem?_transpose`, `getD_transpose`, `getElem_transpose`, `ne_nil_of_mem_transpose`,
  `flatten_transpose_perm`, `pairwise_length_transpose`, `getElem?_filterMap_getElem?` and
  `transpose_transpose_of_pairwise`. The proofs of `List.transpose_cons` and
  `List.flatten_transpose_perm` follow its `mapM_transposePop`, `transposeGo_toList` and
  `flatten_zipCons_perm`, with `List.zipWithAll` in the place of its `zipCons`.
-/

public section

namespace List

variable {α β : Type*}

/-! ### Transposing row by row -/

/-- The transpose of the empty list of rows is empty. -/
@[simp]
theorem transpose_nil : ([] : List (List α)).transpose = [] := by
  simp [transpose]

/-- The loop of `List.transpose` puts the entries of `l` in front of the rows of `L`, one each. The
lengthened rows, followed by the entries of `l` that are left over as rows of length one, are the
rows of `List.zipWithAll`. -/
private theorem run_mapM_pop_append (l : List α) (L : List (List α)) :
    (StateT.run (m := Id) (L.mapM (m := StateM (List α)) transpose.pop) l).run.1 ++
        (StateT.run (m := Id) (L.mapM (m := StateM (List α)) transpose.pop) l).run.2.map ([·]) =
      zipWithAll (fun a c => a.toList ++ c.getD []) l L := by
  induction L generalizing l with
  | nil => simp
  | cons c L ih =>
    -- Both cases are the defining equations of `transpose.pop`.
    have hpop : StateT.run (m := Id) (transpose.pop c) l = pure (l.head?.toList ++ c, l.tail) := by
      cases l <;> rfl
    rw [mapM_cons, StateT.run_bind, hpop, pure_bind]
    cases l <;> simp [ih]

/-- One step of `List.transpose`, on lists instead of arrays. -/
private theorem toList_go (l : List α) (A : Array (List α)) :
    (transpose.go l A).toList = zipWithAll (fun a c => a.toList ++ c.getD []) l A.toList := by
  have h : StateT.run (m := Id) (A.mapM (m := StateM (List α)) transpose.pop) l =
      (fun p => (p.1.toArray, p.2)) <$>
        StateT.run (m := Id) (A.toList.mapM (m := StateM (List α)) transpose.pop) l := by
    rw [Array.mapM_eq_mapM_toList, StateT.run_map]
  -- `transpose.go` applies the state action to `l` without `StateT.run`.
  rw [StateT.run] at h
  rw [← run_mapM_pop_append, transpose.go, h]
  -- What is left is to evaluate `<$>` in the identity monad.
  simp [Functor.map, Id.run]

/-- **Transposing a list of rows with first row `l`** puts the entries of `l` in front of the rows
of the transpose of the remaining rows, one each. Entries of `l` that are left over form new rows of
length one, and rows that are left over are unchanged. -/
theorem transpose_cons (l : List α) (L : List (List α)) :
    (l :: L).transpose = zipWithAll (fun a c => a.toList ++ c.getD []) l L.transpose := by
  simp only [transpose, foldr_cons, toList_go]

/-! ### Entries of the transpose -/

/-- Row `j` of the transpose consists of the entries in column `j`, and there is no such row when
column `j` is empty. -/
theorem getElem?_transpose (L : List (List α)) (j : ℕ) :
    L.transpose[j]? =
      if L.filterMap (·[j]?) = [] then none else some (L.filterMap (·[j]?)) := by
  induction L with
  | nil => simp
  | cons l L ih =>
    rw [transpose_cons, getElem?_zipWithAll, ih, filterMap_cons]
    cases l[j]? <;> split_ifs <;> simp_all

/-- **The rows of the transpose**: row `j` consists of the entries in column `j`. Rows beyond the
last one are read as empty. -/
theorem getD_transpose (L : List (List α)) (j : ℕ) :
    L.transpose.getD j [] = L.filterMap (·[j]?) := by
  rw [getD_eq_getElem?_getD, getElem?_transpose]
  split_ifs with h <;> simp [h]

/-- Row `j` of the transpose, when there is one, consists of the entries in column `j`. -/
@[simp]
theorem getElem_transpose (L : List (List α)) {j : ℕ} (hj : j < L.transpose.length) :
    L.transpose[j] = L.filterMap (·[j]?) := by
  rw [← getD_eq_getElem _ [] hj, getD_transpose]

/-- No row of a transpose is empty. -/
@[simp]
theorem nil_notMem_transpose (L : List (List α)) : [] ∉ L.transpose := by
  intro h
  obtain ⟨j, hj⟩ := mem_iff_getElem?.mp h
  rw [getElem?_transpose] at hj
  split_ifs at hj with hnil
  exact hnil (Option.some_injective _ hj)

/-- The transpose has a row `j` exactly when some row has an entry in column `j`. -/
theorem lt_length_transpose_iff {L : List (List α)} {j : ℕ} :
    j < L.transpose.length ↔ ∃ l ∈ L, j < l.length := by
  rw [← not_le, ← getElem?_eq_none_iff, getElem?_transpose]
  simp [filterMap_eq_nil_iff]

/-- The transpose is empty exactly when every row is empty. -/
@[simp]
theorem transpose_eq_nil_iff {L : List (List α)} : L.transpose = [] ↔ ∀ l ∈ L, l = [] := by
  rw [← not_iff_not, ← ne_eq, ← length_pos_iff, lt_length_transpose_iff]
  simp [length_pos_iff]

/-- The transpose of rows of weakly decreasing lengths has as many rows as the first row has
entries. -/
theorem length_transpose {L : List (List α)} (h : (L.map length).SortedGE) :
    L.transpose.length = (L.headD []).length := by
  refine eq_of_forall_lt_iff fun j => lt_length_transpose_iff.trans ?_
  cases L with
  | nil => simp
  | cons l L =>
    refine ⟨fun ⟨r, hr, hj⟩ => hj.trans_le ?_, fun hj => ⟨l, mem_cons_self, hj⟩⟩
    exact h.pairwise.rel_head (mem_map_of_mem hr)

/-- **Transposing preserves the entries**, with multiplicity. -/
theorem flatten_transpose_perm (L : List (List α)) : L.transpose.flatten.Perm L.flatten := by
  have hzip (l : List α) (L : List (List α)) :
      (zipWithAll (fun a c => a.toList ++ c.getD []) l L).flatten.Perm (l ++ L.flatten) := by
    induction l generalizing L with
    | nil => simp
    | cons a l ih =>
      cases L with
      | nil => simpa using ih []
      | cons c L => simpa using ((ih L).append_left c).trans (by simp [perm_append_comm_assoc])
  induction L with
  | nil => simp
  | cons l L ih =>
    rw [transpose_cons, flatten_cons]
    exact (hzip _ _).trans (ih.append_left l)

/-- Transposing commutes with relabelling the entries. -/
@[simp]
theorem transpose_map (f : α → β) (L : List (List α)) :
    (L.map (map f)).transpose = L.transpose.map (map f) := by
  refine ext_getElem? fun j => ?_
  have h : (L.map (map f)).filterMap (·[j]?) = (L.filterMap (·[j]?)).map f := by
    simp [filterMap_map, map_filterMap]
  rw [getElem?_transpose, getElem?_map, getElem?_transpose, h]
  split_ifs <;> simp_all

/-- The row lengths of a transpose weakly decrease. -/
@[simp]
theorem sortedGE_map_length_transpose (L : List (List α)) :
    (L.transpose.map length).SortedGE := by
  refine (pairwise_iff_getElem.mpr fun i j hi hj hij => ?_).sortedGE
  rw [length_map] at hi hj
  simp only [getElem_map, getElem_transpose, length_filterMap_eq_countP]
  exact countP_mono_left fun l _ h => by simp at h ⊢; omega

/-- **The entries of the transpose** of rows of weakly decreasing lengths: the entry in row `j` and
column `i` is the entry of the given rows in row `i` and column `j`. Rows beyond the last one are
read as empty. -/
theorem getElem?_getD_transpose {L : List (List α)} (h : (L.map length).SortedGE) (i j : ℕ) :
    (L.transpose.getD j [])[i]? = (L.getD i [])[j]? := by
  rw [getD_transpose]
  induction L generalizing i with
  | nil => simp
  | cons l L ih =>
    obtain ⟨hl, hL⟩ := pairwise_cons.mp h.pairwise
    rw [filterMap_cons]
    cases hlj : l[j]? with
    | some a => cases i <;> simp [hlj, ih hL.sortedGE]
    | none =>
      -- The rows below `l` are no longer than `l`, so column `j` is empty.
      have hnil : L.filterMap (·[j]?) = [] := filterMap_eq_nil_iff.mpr fun r hr =>
        getElem?_eq_none ((hl _ (mem_map_of_mem hr)).trans (getElem?_eq_none_iff.mp hlj))
      cases i with
      | zero => simp [hlj, hnil]
      | succ i => simpa [hnil] using ih hL.sortedGE i

/-- **The row lengths of the transpose** of rows of weakly decreasing lengths: row `j` of the
transpose is longer than `i` exactly when row `i` of the given rows is longer than `j`. Rows beyond
the last one are read as empty. -/
theorem lt_length_getD_transpose_iff {L : List (List α)} (h : (L.map length).SortedGE) {i j : ℕ} :
    i < (L.transpose.getD j []).length ↔ j < (L.getD i []).length := by
  rw [← not_le, ← not_le, ← getElem?_eq_none_iff, ← getElem?_eq_none_iff,
    getElem?_getD_transpose h]

/-- **Transposing twice** gives back a list of nonempty rows of weakly decreasing lengths. -/
@[simp]
theorem transpose_transpose {L : List (List α)} (hnil : [] ∉ L) (h : (L.map length).SortedGE) :
    L.transpose.transpose = L :=
  eq_of_forall_getD_eq (nil_notMem_transpose _) hnil fun i => ext_getElem? fun j => by
    rw [getElem?_getD_transpose (sortedGE_map_length_transpose L), getElem?_getD_transpose h]

end List
