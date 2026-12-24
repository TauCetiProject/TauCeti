/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Fin.Basic

/-!
# Monotonicity on `Fin n` from adjacent indices

A function on `Fin n` is strictly monotone exactly when it increases from each index `i` to the
next one, `⟨i + 1, h⟩` with `h : i + 1 < n`; the same holds for monotone, strictly antitone and
antitone functions. Mathlib states these criteria on `Fin (n + 1)` through `Fin.castSucc` and
`Fin.succ` (`Fin.strictMono_iff_lt_succ` and its companions); the forms here allow every length
`n`, including `0`.

## Main results

* `Fin.strictMono_iff_lt_mk_add_one`, `Fin.monotone_iff_le_mk_add_one`,
  `Fin.strictAnti_iff_mk_add_one_lt` and `Fin.antitone_iff_mk_add_one_le`: the adjacent criteria.
-/

public section

namespace Fin

variable {α : Type*} [Preorder α] {n : ℕ} {f : Fin n → α}

/-- A function on `Fin n` is strictly monotone exactly when `f i < f (i + 1)` whenever
`i + 1 < n`. -/
theorem strictMono_iff_lt_mk_add_one :
    StrictMono f ↔ ∀ (i : Fin n) (h : (i : ℕ) + 1 < n), f i < f ⟨i + 1, h⟩ := by
  obtain _ | n := n
  · exact iff_of_true (Subsingleton.strictMono f) fun i ↦ i.elim0
  rw [strictMono_iff_lt_succ]
  exact ⟨fun hf i h ↦ hf ⟨i, by omega⟩, fun hf i ↦ hf i.castSucc (by simp)⟩

/-- A function on `Fin n` is monotone exactly when `f i ≤ f (i + 1)` whenever `i + 1 < n`. -/
theorem monotone_iff_le_mk_add_one :
    Monotone f ↔ ∀ (i : Fin n) (h : (i : ℕ) + 1 < n), f i ≤ f ⟨i + 1, h⟩ := by
  obtain _ | n := n
  · exact iff_of_true (Subsingleton.monotone f) fun i ↦ i.elim0
  rw [monotone_iff_le_succ]
  exact ⟨fun hf i h ↦ hf ⟨i, by omega⟩, fun hf i ↦ hf i.castSucc (by simp)⟩

/-- A function on `Fin n` is strictly antitone exactly when `f (i + 1) < f i` whenever
`i + 1 < n`. -/
theorem strictAnti_iff_mk_add_one_lt :
    StrictAnti f ↔ ∀ (i : Fin n) (h : (i : ℕ) + 1 < n), f ⟨i + 1, h⟩ < f i := by
  obtain _ | n := n
  · exact iff_of_true (Subsingleton.strictAnti f) fun i ↦ i.elim0
  rw [strictAnti_iff_succ_lt]
  exact ⟨fun hf i h ↦ hf ⟨i, by omega⟩, fun hf i ↦ hf i.castSucc (by simp)⟩

/-- A function on `Fin n` is antitone exactly when `f (i + 1) ≤ f i` whenever `i + 1 < n`. -/
theorem antitone_iff_mk_add_one_le :
    Antitone f ↔ ∀ (i : Fin n) (h : (i : ℕ) + 1 < n), f ⟨i + 1, h⟩ ≤ f i := by
  obtain _ | n := n
  · exact iff_of_true (Subsingleton.antitone f) fun i ↦ i.elim0
  rw [antitone_iff_succ_le]
  exact ⟨fun hf i h ↦ hf ⟨i, by omega⟩, fun hf i ↦ hf i.castSucc (by simp)⟩

end Fin
