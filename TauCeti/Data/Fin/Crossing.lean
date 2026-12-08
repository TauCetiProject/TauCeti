/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Fin.Basic

/-!
# Steps of a tuple across a value

Read a tuple `f : Fin (k + 1) → α` in a linear order as the path `f 0 → f 1 → ⋯ → f k`. If the
path starts at or below `c` and ends above `c`, one of its steps crosses `c`: some `l : Fin k`
has `f l.castSucc ≤ c < f l.succ` (`Fin.exists_castSucc_le_and_lt_succ`). Along a monotone path
at most one step crosses `c` (`Monotone.eq_of_castSucc_le_and_lt_succ`). So such a path either has
a decreasing step or crosses `c` in exactly one step
(`Fin.exists_succ_lt_castSucc_or_existsUnique_castSucc_le_and_lt_succ`).

A nondecreasing path `0 = x₀ ≤ x₁ ≤ ⋯ ≤ xₖ = n` cuts a tuple `a₁, …, aₙ` into the consecutive,
possibly empty, blocks between the `xⱼ`; these two statements say that each input lies in
exactly one block.

If the path has at least one step and only `f 0 ≤ c ≤ f (last k)`, some step `l` contains `c` in
the weak sense `f l.castSucc ≤ c ≤ f l.succ` (`Fin.exists_castSucc_le_and_le_succ`).

For a tuple in any type, a path whose values at two steps `i ≤ j` differ changes value at some
step between them (`Fin.exists_le_castSucc_and_succ_le_and_ne`).
-/

public section

namespace Fin

/-- **A path across `c` has a step across `c`.** A tuple `f : Fin (k + 1) → α` with
`f 0 ≤ c < f (last k)` has a step `l` with `f l.castSucc ≤ c < f l.succ`. -/
theorem exists_castSucc_le_and_lt_succ {α : Type*} [LinearOrder α] {k : ℕ}
    (f : Fin (k + 1) → α) {c : α} (h0 : f 0 ≤ c) (hk : c < f (last k)) :
    ∃ l : Fin k, f l.castSucc ≤ c ∧ c < f l.succ := by
  induction k with
  | zero => exact absurd (h0.trans_lt hk) (lt_irrefl _)
  | succ k ih =>
    by_cases h : c < f (last k).castSucc
    · obtain ⟨l, hl⟩ := ih (f ∘ castSucc) h0 h
      exact ⟨l.castSucc, by rw [succ_castSucc]; exact hl⟩
    · exact ⟨last k, not_lt.mp h, by simpa using hk⟩

end Fin

/-- **Along a monotone path at most one step crosses `c`.** -/
theorem Monotone.eq_of_castSucc_le_and_lt_succ {α : Type*} [Preorder α] {k : ℕ}
    {f : Fin (k + 1) → α} (hf : Monotone f) {c : α} {l l' : Fin k}
    (h : f l.castSucc ≤ c ∧ c < f l.succ) (h' : f l'.castSucc ≤ c ∧ c < f l'.succ) : l = l' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact lt_irrefl c ((h.2.trans_le (hf (Fin.succ_le_castSucc_iff.mpr hlt))).trans_le h'.1)
  · exact lt_irrefl c ((h'.2.trans_le (hf (Fin.succ_le_castSucc_iff.mpr hlt))).trans_le h.1)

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
  by_contra! hc
  -- Every step from `i` to `j` preserves the value of `f`.
  have key (m : ℕ) (hm : (i : ℕ) + m ≤ j) : f ⟨i + m, by omega⟩ = f i := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have hl : (i : ℕ) + m < k := by omega
      exact (hc ⟨i + m, hl⟩ (le_def.mpr (by simp)) (le_def.mpr (by simp; omega))).symm.trans
        (ih (by omega))
  exact h ((key (j - i) (by omega)).symm.trans (congrArg f (Fin.ext (by simp; omega))))

end Fin

namespace Fin

/-- **A path has a step containing each value between its ends.** A tuple
`f : Fin (k + 1) → α` with at least one step and `f 0 ≤ c ≤ f (last k)` has a step `l` with
`f l.castSucc ≤ c ≤ f l.succ`. -/
theorem exists_castSucc_le_and_le_succ {α : Type*} [LinearOrder α] {k : ℕ}
    (f : Fin (k + 1) → α) (hk : k ≠ 0) {c : α} (h0 : f 0 ≤ c) (h1 : c ≤ f (last k)) :
    ∃ l : Fin k, f l.castSucc ≤ c ∧ c ≤ f l.succ := by
  induction k with
  | zero => exact absurd rfl hk
  | succ k ih =>
    by_cases h : c ≤ f (last k).castSucc
    · rcases eq_or_ne k 0 with rfl | hk'
      · exact ⟨0, h0, h1⟩
      · obtain ⟨l, hl, hl'⟩ := ih (f ∘ castSucc) hk' h0 h
        exact ⟨l.castSucc, hl, by rw [succ_castSucc]; exact hl'⟩
    · exact ⟨last k, (not_le.mp h).le, by simpa using h1⟩

end Fin
