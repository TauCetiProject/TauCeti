/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Data.List.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Tactic.FinCases

/-!
# Sublists picked out by positions

The entries of a list at increasing positions form a sublist.

## Main results

* `List.triple_getElem_sublist`: the entries at positions `i < j < k` of a list form the sublist
  `[l[i], l[j], l[k]]`.

Adapted from B. Braams, `lean-COMB`, `COMB/Catalan/Families.lean`
(<https://github.com/bjbraams/lean-COMB>), `sublist_triple`.
-/

public section

namespace List

/-- Entries at increasing positions `i < j < k` of a list form a sublist. -/
theorem triple_getElem_sublist {α : Type*} (l : List α) {i j k : ℕ}
    (hij : i < j) (hjk : j < k) (hk : k < l.length) : [l[i], l[j], l[k]] <+ l := by
  rw [sublist_iff_exists_fin_orderEmbedding_get_eq]
  refine ⟨OrderEmbedding.ofStrictMono ![⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, hk⟩] ?_, ?_⟩
  · rw [Fin.strictMono_iff_lt_succ]
    intro a
    fin_cases a <;> simpa [Fin.lt_def]
  · intro a
    fin_cases a <;> simp

end List
