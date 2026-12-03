/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Words.FailureFunction

/-!
# The failure-function recurrence

Appending a letter extends precisely those borders whose next letter matches it.
`List.borderLength_append_singleton` expresses the longest border of the extended word
as a finite supremum over these candidates. Together with the failure-link description
of borders, this gives the recurrence used to construct a pattern's failure table.

The border extension argument is the elementary cancellation of a common last letter;
see Knuth, Morris and Pratt, *Fast Pattern Matching in Strings*, SIAM Journal on Computing
6 (1977), §2, pp. 327–328, for failure links and the failure-table construction.
-/

public section

namespace List

variable {α : Type*}

open scoped Classical in
/-- The longest proper border after appending a letter is the largest extended border
whose next letter matches, or zero if there is no such border. -/
theorem borderLength_append_singleton (w : List α) (a : α) :
    (w ++ [a]).borderLength =
      ((Finset.range w.length).filter fun i ↦ w.take i <:+ w ∧ w[i]? = some a).sup
        (· + 1) := by
  classical
  have hext (i : ℕ) (hi : i < w.length) :
      w.take (i + 1) <:+ w ++ [a] ↔ w.take i <:+ w ∧ w[i]? = some a := by
    rw [take_succ_eq_append_getElem hi, suffix_append_inj_of_length_eq (by rfl)]
    simp [getElem?_eq_getElem hi]
  apply Nat.le_antisymm
  · rw [borderLength_def]
    apply Finset.sup_le
    intro j hj
    obtain ⟨hj, hs⟩ := Finset.mem_filter.mp hj
    have hjlen : j ≤ w.length := by
      simp only [Finset.mem_range, length_append, length_singleton] at hj
      omega
    cases j with
    | zero => exact Nat.zero_le _
    | succ i =>
      have hi : i < w.length := by omega
      rw [take_append_of_le_length hjlen] at hs
      obtain ⟨hs, ha⟩ := (hext i hi).mp hs
      exact Finset.le_sup (f := fun i ↦ i + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hs, ha⟩)
  · apply Finset.sup_le
    intro i hi
    obtain ⟨hi, hs, ha⟩ := Finset.mem_filter.mp hi
    have hilen : i < w.length := Finset.mem_range.mp hi
    apply le_borderLength (by simp only [length_append, length_singleton]; omega)
    rw [take_append_of_le_length (by omega)]
    exact (hext i hilen).mpr ⟨hs, ha⟩

/-- A single letter has no nonempty proper border. -/
@[simp] theorem borderLength_singleton (a : α) : ([a] : List α).borderLength = 0 := by
  simpa using borderLength_append_singleton ([] : List α) a

end List
