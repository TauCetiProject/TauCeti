/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Insert

/-!
# Pair sequences padded by a constant

This module defines `TauCeti.pairSeq a b c : ℕ → α`, the sequence with entries `a`, `b`, and
then `c` from index `2` onwards, together with its evaluation, range, universal quantification,
and pairwise relation lemmas.
-/

public section

namespace TauCeti

/-- A two-element sequence `a, b` padded by `c` from index `2` onwards. -/
def pairSeq {α : Type*} (a b c : α) : ℕ → α
  | 0 => a
  | 1 => b
  | _ + 2 => c

@[simp]
theorem pairSeq_zero {α : Type*} (a b c : α) : pairSeq a b c 0 = a :=
  (rfl)

@[simp]
theorem pairSeq_one {α : Type*} (a b c : α) : pairSeq a b c 1 = b :=
  (rfl)

@[simp]
theorem pairSeq_succ_succ {α : Type*} (a b c : α) (n : ℕ) : pairSeq a b c (n + 2) = c :=
  (rfl)

theorem range_pairSeq {α : Type*} (a b c : α) : Set.range (pairSeq a b c) = {a, b, c} := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, rfl⟩
    match n with
    | 0 => exact .inl rfl
    | 1 => exact .inr (.inl rfl)
    | _ + 2 => exact .inr (.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

theorem forall_pairSeq_iff {α : Type*} {P : α → Prop} {a b c : α} :
    (∀ n, P (pairSeq a b c n)) ↔ P a ∧ P b ∧ P c := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨ha, hb, hc⟩ (_ | _ | _)
    · exact ha
    · exact hb
    · exact hc

theorem pairwise_pairSeq {α : Type*} {r : α → α → Prop} {a b c : α}
    (hr : ∀ {x y}, r x y → r y x)
    (hab : r a b) (hac : r a c) (hbc : r b c) (hcc : r c c) :
    Pairwise (Function.onFun r (pairSeq a b c)) := by
  intro i j hij
  match i, j with
  | 0, 0 | 1, 1 => exact absurd rfl hij
  | 0, 1 => exact hab
  | 1, 0 => exact hr hab
  | 0, _ + 2 => exact hac
  | _ + 2, 0 => exact hr hac
  | 1, _ + 2 => exact hbc
  | _ + 2, 1 => exact hr hbc
  | _ + 2, _ + 2 => exact hcc

end TauCeti
