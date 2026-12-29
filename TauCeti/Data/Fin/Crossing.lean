/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Fin.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Fin

/-!
# Steps of a tuple across a value

A predicate on `Fin (k + 1)` that starts false and ends true changes from false to true at
some step (`Fin.exists_not_castSucc_and_succ`); more generally, one that is false at `a` and true at
`b ≥ a` changes at a step between `a` and `b` (`Fin.exists_not_castSucc_and_succ_of_le`). No
monotonicity is required.

Read a tuple `f : Fin (k + 1) → α` in a linear order as the path `f 0 → f 1 → ⋯ → f k`. If the
path starts at or below `c` and ends above `c`, one of its steps crosses `c`: some `l : Fin k`
has `f l.castSucc ≤ c < f l.succ` (`Fin.exists_castSucc_le_and_lt_succ`). More generally, if
`f a ≤ c < f b` for `a ≤ b`, such a step lies between `a` and `b`
(`Fin.exists_castSucc_le_and_lt_succ_of_le`). Along a monotone path
at most one step crosses `c` (`Monotone.eq_of_castSucc_le_and_lt_succ`). So such a path either has
a decreasing step or crosses `c` in exactly one step
(`Fin.exists_succ_lt_castSucc_or_existsUnique_castSucc_le_and_lt_succ`).

A nondecreasing path `0 = x₀ ≤ x₁ ≤ ⋯ ≤ xₖ = n` cuts a tuple `a₁, …, aₙ` into the consecutive,
possibly empty, blocks between the `xⱼ`; these two statements say that each input lies in
exactly one block.

For `s : Fin (n + 1) → Fin (m + 1)` and `a ≤ b`, the intervals `[s i, s (i + 1))` with
`a ≤ i < b` therefore cover `[s a, s b)`, so bounds over them combine
(`Fin.le_of_forall_adjacent_le`).

A monotone path in finitely many values that is long enough stays at one value along a window of
any prescribed length (`Monotone.exists_forall_apply_add_eq`): a cut of `a₁, …, aₙ` into many blocks
has a long run of empty ones.

For a tuple in any type, a path whose values at two steps `i ≤ j` differ changes value at some
step between them (`Fin.exists_le_castSucc_and_succ_le_and_ne`).
-/

public section

namespace Fin

/-- If a predicate fails at `a` and holds at `b ≥ a`, then at some step between `a` and `b` it
fails at the left endpoint and holds at the right endpoint. -/
theorem exists_not_castSucc_and_succ_of_le {k : ℕ} (p : Fin (k + 1) → Prop) {a b : Fin (k + 1)}
    (hab : a ≤ b) (ha : ¬ p a) (hb : p b) :
    ∃ l : Fin k, a ≤ l.castSucc ∧ l.castSucc < b ∧ ¬ p l.castSucc ∧ p l.succ := by
  induction b using Fin.induction with
  | zero => exact absurd (Fin.le_zero_iff.mp hab ▸ hb) ha
  | succ i ih =>
    by_cases hai : a ≤ i.castSucc
    · by_cases hp : p i.castSucc
      · obtain ⟨l, h₁, h₂, h₃, h₄⟩ := ih hai hp
        exact ⟨l, h₁, h₂.trans i.castSucc_lt_succ, h₃, h₄⟩
      · exact ⟨i, hai, i.castSucc_lt_succ, hp, hb⟩
    · -- Otherwise `a = b`, which contradicts `¬ p a` and `p b`.
      obtain rfl := le_antisymm hab (Fin.castSucc_lt_iff_succ_le.mp (not_le.mp hai))
      exact absurd hb ha

/-- If a predicate fails at the first index and holds at the last, then at some step
it fails at the left endpoint and holds at the right endpoint. -/
theorem exists_not_castSucc_and_succ {k : ℕ} (p : Fin (k + 1) → Prop)
    (h0 : ¬ p 0) (hk : p (last k)) : ∃ l : Fin k, ¬ p l.castSucc ∧ p l.succ := by
  obtain ⟨l, -, -, hl⟩ := exists_not_castSucc_and_succ_of_le p (Fin.zero_le _) h0 hk
  exact ⟨l, hl⟩

/-- **A path across `c` between `a` and `b` has a step across `c` between `a` and `b`.** A tuple
`f : Fin (k + 1) → α` with `f a ≤ c < f b` for `a ≤ b` has a step `l` with `a ≤ l < b` and
`f l.castSucc ≤ c < f l.succ`. -/
theorem exists_castSucc_le_and_lt_succ_of_le {α : Type*} [LinearOrder α] {k : ℕ}
    (f : Fin (k + 1) → α) {a b : Fin (k + 1)} (hab : a ≤ b) {c : α} (ha : f a ≤ c)
    (hb : c < f b) :
    ∃ l : Fin k, a ≤ l.castSucc ∧ l.castSucc < b ∧ f l.castSucc ≤ c ∧ c < f l.succ := by
  obtain ⟨l, h₁, h₂, h₃, h₄⟩ :=
    exists_not_castSucc_and_succ_of_le (fun i ↦ c < f i) hab (not_lt.mpr ha) hb
  exact ⟨l, h₁, h₂, not_lt.mp h₃, h₄⟩

/-- **A path across `c` has a step across `c`.** A tuple `f : Fin (k + 1) → α` with
`f 0 ≤ c < f (last k)` has a step `l` with `f l.castSucc ≤ c < f l.succ`. -/
theorem exists_castSucc_le_and_lt_succ {α : Type*} [LinearOrder α] {k : ℕ}
    (f : Fin (k + 1) → α) {c : α} (h0 : f 0 ≤ c) (hk : c < f (last k)) :
    ∃ l : Fin k, f l.castSucc ≤ c ∧ c < f l.succ := by
  obtain ⟨l, -, -, hl⟩ := exists_castSucc_le_and_lt_succ_of_le f (Fin.zero_le _) h0 hk
  exact ⟨l, hl⟩

/-- **Bounds over the intervals between adjacent values combine.** For
`s : Fin (n + 1) → Fin (m + 1)` and `a ≤ b`, if `V i ≤ U l` for `s i ≤ l < s (i + 1)` and
`w ≤ V i` for `a ≤ i < b`, then `w ≤ U l` for `s a ≤ l < s b`: the intervals `[s i, s (i + 1))`
with `a ≤ i < b` cover `[s a, s b)`. -/
theorem le_of_forall_adjacent_le {β : Type*} [Preorder β] {n m : ℕ}
    {s : Fin (n + 1) → Fin (m + 1)} {U : Fin m → β} {V : Fin n → β}
    (hV : ∀ i l, s i.castSucc ≤ l.castSucc → l.castSucc < s i.succ → V i ≤ U l)
    {a b : Fin (n + 1)} (hab : a ≤ b) {w : β}
    (hw : ∀ i : Fin n, a ≤ i.castSucc → i.castSucc < b → w ≤ V i)
    (l : Fin m) (h₁ : s a ≤ l.castSucc) (h₂ : l.castSucc < s b) : w ≤ U l := by
  obtain ⟨i, hi₁, hi₂, hi₃, hi₄⟩ := exists_castSucc_le_and_lt_succ_of_le s hab h₁ h₂
  exact (hw i hi₁ hi₂).trans (hV i l hi₃ hi₄)

end Fin

/-- **Along a monotone path at most one step crosses `c`.** -/
theorem Monotone.eq_of_castSucc_le_and_lt_succ {α : Type*} [Preorder α] {k : ℕ}
    {f : Fin (k + 1) → α} (hf : Monotone f) {c : α} {l l' : Fin k}
    (h : f l.castSucc ≤ c ∧ c < f l.succ) (h' : f l'.castSucc ≤ c ∧ c < f l'.succ) : l = l' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact lt_irrefl c ((h.2.trans_le (hf (Fin.succ_le_castSucc_iff.mpr hlt))).trans_le h'.1)
  · exact lt_irrefl c ((h'.2.trans_le (hf (Fin.succ_le_castSucc_iff.mpr hlt))).trans_le h.1)

open Finset in
/-- **A long monotone path is constant along a window.** A monotone path of length at least
`card α * K` in a finite partial order `α` takes the same value at `K + 1` consecutive points. -/
theorem Monotone.exists_forall_apply_add_eq {α : Type*} [PartialOrder α] [Fintype α] {k K : ℕ}
    {f : Fin (k + 1) → α} (hf : Monotone f) (hk : Fintype.card α * K ≤ k) :
    ∃ (s : ℕ) (hs : s + K ≤ k), ∀ (l : ℕ) (hl : l ≤ K),
      f ⟨s + l, by omega⟩ = f ⟨s, by omega⟩ := by
  classical
  -- Some value is taken at more than `K` points, so the first and last of them are `K` apart.
  obtain ⟨y, hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f (n := K)
    (by rw [Fintype.card_fin]; omega)
  have hne : ({x | f x = y} : Finset _).Nonempty := card_pos.mp (by omega)
  have hst := (card_le_card (t := Icc (min' _ hne) (max' _ hne)) fun x hx => mem_Icc.mpr
    ⟨min'_le _ x hx, le_max' _ x hx⟩).trans_lt' hy
  rw [Fin.card_Icc] at hst
  have heq := (mem_filter.mp (min'_mem _ hne)).2.trans (mem_filter.mp (max'_mem _ hne)).2.symm
  generalize min' _ hne = s, max' _ hne = t at hst heq
  refine ⟨s, by omega, fun l hl =>
    hf.eq_of_ge_of_le heq (Fin.le_def.mpr (Nat.le_add_right _ _)) (Fin.le_def.mpr ?_)⟩
  simp only
  omega

namespace Fin

/-- **A path across `c` either has a decreasing step or crosses `c` in exactly one step.** A
tuple `f : Fin (k + 1) → α` with `f 0 ≤ c < f (last k)` either has a step `l` with
`f l.succ < f l.castSucc`, or has exactly one step `l` with `f l.castSucc ≤ c < f l.succ`. -/
theorem exists_succ_lt_castSucc_or_existsUnique_castSucc_le_and_lt_succ {α : Type*}
    [LinearOrder α] {k : ℕ} (f : Fin (k + 1) → α) {c : α} (h0 : f 0 ≤ c) (hk : c < f (last k)) :
    (∃ l : Fin k, f l.succ < f l.castSucc) ∨ ∃! l : Fin k, f l.castSucc ≤ c ∧ c < f l.succ := by
  by_cases hdec : ∃ l : Fin k, f l.succ < f l.castSucc
  · exact Or.inl hdec
  · push Not at hdec
    obtain ⟨l, hl⟩ := exists_castSucc_le_and_lt_succ f h0 hk
    exact Or.inr ⟨l, hl, fun l' hl' =>
      (monotone_iff_le_succ.mpr hdec).eq_of_castSucc_le_and_lt_succ hl' hl⟩

end Fin

namespace Fin

/-- **A path whose values at two steps differ changes value at a step in between.** If
`f i ≠ f j` for `i ≤ j`, some step `l` between `i` and `j` has `f l.castSucc ≠ f l.succ`. -/
theorem exists_le_castSucc_and_succ_le_and_ne {α : Type*} {k : ℕ} (f : Fin (k + 1) → α)
    {i j : Fin (k + 1)} (hij : i ≤ j) (h : f i ≠ f j) :
    ∃ l : Fin k, i ≤ l.castSucc ∧ l.succ ≤ j ∧ f l.castSucc ≠ f l.succ := by
  obtain ⟨l, h₁, h₂, h₃, h₄⟩ :=
    exists_not_castSucc_and_succ_of_le (fun l ↦ f l ≠ f i) hij (not_not.mpr rfl) h.symm
  exact ⟨l, h₁, Fin.castSucc_lt_iff_succ_le.mp h₂, fun he ↦ h₄ (he ▸ not_not.mp h₃)⟩

end Fin
