/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Range

/-!
# One-hot Boolean lists

`List.oneHot j d` is the length-`j` Boolean list whose `t`-th entry is `true` exactly when
`t = d`. It represents a value `d < j` as a single-bit indicator block, with `true` absent when
`j ≤ d`.

## Main definitions

* `List.oneHot`: the length-`j` Boolean list with `true` at position `d` and `false` elsewhere.

## Main results

* `List.length_oneHot`: `(oneHot j d).length = j`.
* `List.getElem_oneHot`: `(oneHot j d)[t] = decide (t = d)`.
* `List.true_mem_oneHot_iff`: `true ∈ oneHot j d ↔ d < j`.
* `List.idxOf_true_oneHot`: `(oneHot j d).idxOf true = min d j`.
-/

public section

namespace List

/-- The length-`j` one-hot Boolean list with `true` at position `d` and `false` elsewhere. -/
def oneHot (j d : ℕ) : List Bool :=
  (range j).map fun t => decide (t = d)

/-- Unfolding lemma for `List.oneHot`. -/
theorem oneHot_def (j d : ℕ) :
    oneHot j d = (range j).map fun t => decide (t = d) := by
  rw [oneHot]

/-- A one-hot list of width `j` has length `j`. -/
@[simp]
theorem length_oneHot (j d : ℕ) : (oneHot j d).length = j := by
  simp [oneHot]

/-- Entry `t` of `oneHot j d` is `decide (t = d)`. -/
@[simp]
theorem getElem_oneHot {j d t : ℕ} (ht : t < (oneHot j d).length) :
    (oneHot j d)[t] = decide (t = d) := by
  simp [oneHot]

/-- `true` belongs to `oneHot j d` if and only if `d < j`. -/
@[simp]
theorem true_mem_oneHot_iff {j d : ℕ} : true ∈ oneHot j d ↔ d < j := by
  simp [oneHot]

/-- The first occurrence of `true` in `oneHot j d` is `min d j` (returning the length `j` when
`j ≤ d`). -/
@[simp]
theorem idxOf_true_oneHot (j d : ℕ) : (oneHot j d).idxOf true = min d j := by
  by_cases hd : d < j
  · have hmem : true ∈ oneHot j d := true_mem_oneHot_iff.2 hd
    have hlt : (oneHot j d).idxOf true < j := by
      simpa using idxOf_lt_length_of_mem hmem
    have hget : (oneHot j d)[(oneHot j d).idxOf true]'(by simpa using hlt) = true :=
      getElem_idxOf (by simpa using hlt)
    rw [getElem_oneHot, decide_eq_true_eq] at hget
    rw [hget, Nat.min_eq_left hd.le]
  · rw [idxOf_of_notMem (by simp [hd]), length_oneHot, Nat.min_eq_right (Nat.le_of_not_lt hd)]

end List
