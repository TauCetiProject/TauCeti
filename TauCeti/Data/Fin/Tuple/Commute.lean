/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Commuting operations on tuples

Operations on a tuple in different positions commute up to reindexing. This file records two such
statements, beside `Fin.removeNth_removeNth_eq_swap` for two deletions and `Fin.insertNth_insertNth`
for two insertions: a deletion commutes with an insertion in another position, and for an
associative operation two contractions of adjacent entries commute.

## Main results

* `Fin.removeNth_succAbove_insertNth`: deleting entry `j` after inserting at `j.succAbove i`.
* `Fin.contractNth_contractNth`: two contractions of adjacent entries.
-/

public section

namespace Fin

variable {α : Type*} {n : ℕ}

/-- Deleting entry `j` after inserting `a` at `j.succAbove i` is inserting `a` at `i` after deleting
entry `i.predAbove j`. -/
theorem removeNth_succAbove_insertNth (j : Fin (n + 2)) (i : Fin (n + 1)) (a : α)
    (x : Fin (n + 1) → α) :
    j.removeNth ((j.succAbove i).insertNth (α := fun _ ↦ α) a x) =
      i.insertNth a ((i.predAbove j).removeNth x) := by
  symm
  rw [insertNth_eq_iff]
  refine ⟨by simp [removeNth_apply], funext fun k ↦ ?_⟩
  simp only [removeNth_apply]
  rw [← succAbove_succAbove_succAbove_predAbove j i k, insertNth_apply_succAbove]

/-- For an associative operation, contracting adjacent entries at `i ≤ j` in either order gives the
same tuple. For `i = j` this is associativity, applied to the entries `i`, `i + 1` and `i + 2`. -/
theorem contractNth_contractNth {op : α → α → α} [Std.Associative op] {i j : Fin (n + 1)}
    (h : i ≤ j) (x : Fin (n + 3) → α) :
    contractNth j.castSucc op (contractNth i.castSucc.castSucc op x) =
      contractNth i.castSucc op (contractNth j.succ.castSucc op x) := by
  funext k
  rw [le_def] at h
  simp only [contractNth, val_castSucc, val_succ]
  split_ifs <;> first | omega | rfl | (rw [Std.Associative.assoc (op := op)]; rfl)

end Fin
