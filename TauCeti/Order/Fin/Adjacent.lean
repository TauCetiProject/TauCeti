/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Order.Fin.Basic

/-!
# Monotonicity and step bounds on `Fin n` from adjacent indices

A function on `Fin n` is strictly monotone exactly when it increases from each index `i` to the
next one, `⟨i + 1, h⟩` with `h : i + 1 < n`; the same holds for monotone, strictly antitone and
antitone functions. Mathlib states these criteria on `Fin (n + 1)` through `Fin.castSucc` and
`Fin.succ` (`Fin.strictMono_iff_lt_succ` and its companions); the forms here allow every length
`n`, including `0`.

When the step from `i` to `⟨i + 1, h⟩` is bounded above or below by a constant `c` in an ordered
additive commutative monoid, `f i` is bounded linearly by `f 0 + (i : ℕ) • c`.

## Main results

* `Fin.strictMono_iff_lt_mk_add_one`, `Fin.monotone_iff_le_mk_add_one`,
  `Fin.strictAnti_iff_mk_add_one_lt` and `Fin.antitone_iff_mk_add_one_le`: the adjacent criteria.
* `Fin.apply_le_zero_add_nsmul_of_le_add`, `Fin.zero_add_nsmul_le_apply_of_add_le`: linear bounds
  from uniform adjacent step bounds.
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

section StepBound

variable {β : Type*} [AddCommMonoid β] [Preorder β] [IsOrderedAddMonoid β] {g : Fin n → β} {c : β}

/-- If each adjacent step increases `g` by at most `c`, then `g i ≤ g 0 + i • c`. -/
theorem apply_le_zero_add_nsmul_of_le_add
    (h : ∀ (i : Fin n) (hi : (i : ℕ) + 1 < n), g ⟨i + 1, hi⟩ ≤ g i + c) (i : Fin n) :
    g i ≤ g ⟨0, Nat.zero_lt_of_lt i.isLt⟩ + (i : ℕ) • c := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have haux : ∀ (m : ℕ) (hm : m < n), g ⟨m, hm⟩ ≤ g ⟨0, hn⟩ + m • c := by
    intro m
    induction m with
    | zero => intro _; rw [zero_nsmul, add_zero]
    | succ m ih =>
      intro hm
      calc g ⟨m + 1, hm⟩
          ≤ g ⟨m, by omega⟩ + c := h ⟨m, by omega⟩ hm
        _ ≤ g ⟨0, hn⟩ + m • c + c := add_le_add_left (ih (by omega)) c
        _ = g ⟨0, hn⟩ + (m + 1) • c := by rw [add_assoc, succ_nsmul]
  exact haux i.val i.isLt

/-- If each adjacent step increases `g` by at least `c`, then `g 0 + i • c ≤ g i`. -/
theorem zero_add_nsmul_le_apply_of_add_le
    (h : ∀ (i : Fin n) (hi : (i : ℕ) + 1 < n), g i + c ≤ g ⟨i + 1, hi⟩) (i : Fin n) :
    g ⟨0, Nat.zero_lt_of_lt i.isLt⟩ + (i : ℕ) • c ≤ g i := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have haux : ∀ (m : ℕ) (hm : m < n), g ⟨0, hn⟩ + m • c ≤ g ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => intro _; rw [zero_nsmul, add_zero]
    | succ m ih =>
      intro hm
      calc g ⟨0, hn⟩ + (m + 1) • c
          = g ⟨0, hn⟩ + m • c + c := by rw [succ_nsmul, add_assoc]
        _ ≤ g ⟨m, by omega⟩ + c := add_le_add_left (ih (by omega)) c
        _ ≤ g ⟨m + 1, hm⟩ := h ⟨m, by omega⟩ hm
  exact haux i.val i.isLt

end StepBound

end Fin
