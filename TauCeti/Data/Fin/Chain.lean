/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
import TauCeti.Data.Fin.Crossing

/-!
# Chains from segments joined at their ends

Segments `i < m`, each running from a start point `γs i` to an end point `γe i`, where each
segment ends where the next one starts, form a single chain `γ 0, γ 1, …, γ m` of `m + 1` points
in which segment `i` runs from `γ i` to `γ (i + 1)`. This is how a broken trajectory is assembled
from its levels.

## Main results

* `Fin.exists_chain_of_endpoints`: segments joined at their ends, the first starting at `x₀` and
  the last ending at `x₁`, form a chain `x₀ = γ 0, …, γ m = x₁`.
* `Fin.exists_eq_tail_eq_init_of_tail_eq_init` reconstructs a tuple from its overlapping
  initial segment and tail.
* `Fin.exists_eq_rev_castSucc_eq_rev_succ_of_chain` realizes pairs `(s i, t i)` with
  `t j.succ = s j.castSucc` as consecutive entries of a tuple, listed from the end.
* `Fin.apply_castSucc_eq_apply_zero_and_apply_succ_eq_apply_last`: if all steps of a chain but one
  are constant, this step goes from the first point to the last.
-/

public section

namespace Fin

/-- Segments `i < m`, each running from `γs i` to `γe i`, such that each segment ends where the
next one starts, the first one starts at `x₀` and the last one ends at `x₁`, and `x₀ = x₁` if there
are no segments, form a chain `x₀ = γ 0, γ 1, …, γ m = x₁` in which the segment `i` runs from
`γ i` to `γ (i + 1)`. -/
theorem exists_chain_of_endpoints {α : Type*} {m : ℕ} {x₀ x₁ : α} {γs γe : Fin m → α}
    (h0 : m = 0 → x₀ = x₁) (hfirst : ∀ h : 0 < m, γs ⟨0, h⟩ = x₀)
    (hlast : ∀ i : Fin m, (i : ℕ) + 1 = m → γe i = x₁)
    (hjoin : ∀ (i : Fin m) (h : (i : ℕ) + 1 < m), γe i = γs ⟨i + 1, h⟩) :
    ∃ γ : Fin (m + 1) → α, γ 0 = x₀ ∧ γ (Fin.last m) = x₁ ∧
      ∀ i, γ i.castSucc = γs i ∧ γ i.succ = γe i := by
  refine ⟨Fin.lastCases (motive := fun _ ↦ α) x₁ γs, ?_, Fin.lastCases_last,
    fun i ↦ ⟨Fin.lastCases_castSucc _, ?_⟩⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Fin.lastCases_last.trans (h0 rfl).symm
    · rw [show (0 : Fin (m + 1)) = (⟨0, hm⟩ : Fin m).castSucc from Fin.ext (by simp),
        Fin.lastCases_castSucc, hfirst hm]
  · rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt i.isLt) with h | h
    · rw [show i.succ = (⟨i + 1, h⟩ : Fin m).castSucc from Fin.ext (by simp),
        Fin.lastCases_castSucc, hjoin i h]
    · rw [show i.succ = Fin.last m from Fin.ext h, Fin.lastCases_last, hlast i h]

section

variable {α : Sort*} {n : ℕ}

/-- If the tail of `t` agrees with the initial segment of `s`, there is a tuple with tail `s`
and initial segment `t`. -/
theorem exists_eq_tail_eq_init_of_tail_eq_init {s t : Fin (n + 1) → α}
    (hst : tail t = init s) : ∃ x : Fin (n + 2) → α, s = tail x ∧ t = init x := by
  refine ⟨cons (t 0) s, by simp, ?_⟩
  have he := cons_snoc_eq_snoc_cons (t 0) (init s) (s (last n))
  rw [snoc_init_self, ← hst, cons_self_tail] at he
  rw [he, init_snoc]

/-- If `t j.succ = s j.castSucc` for every `j`, there is a tuple `X` whose consecutive pairs,
listed from the end, are `(s i, t i)`. Thus `s i = X i.rev.castSucc` and `t i = X i.rev.succ`. -/
theorem exists_eq_rev_castSucc_eq_rev_succ_of_chain (s t : Fin (n + 1) → α)
    (hst : ∀ j : Fin n, t j.succ = s j.castSucc) :
    ∃ X : Fin (n + 2) → α, s = (fun i ↦ X i.rev.castSucc) ∧ t = fun i ↦ X i.rev.succ := by
  obtain ⟨X, rfl, rfl⟩ :=
    Fin.exists_eq_tail_eq_init_of_tail_eq_init (s := s) (t := t) (funext hst)
  exact ⟨X ∘ Fin.rev, funext fun i ↦ by simp [Fin.rev_castSucc, Fin.tail_def],
    funext fun i ↦ by simp [Fin.rev_succ, Fin.init_def]⟩

end

/-- If consecutive points of a chain are equal except at the `i`-th step, then this step goes from
the first point to the last. -/
theorem apply_castSucc_eq_apply_zero_and_apply_succ_eq_apply_last {α : Type*} {m : ℕ}
    {γ : Fin (m + 1) → α} {i : Fin m} (h : ∀ j ≠ i, γ j.castSucc = γ j.succ) :
    γ i.castSucc = γ 0 ∧ γ i.succ = γ (Fin.last m) := by
  constructor
  · by_contra hne
    obtain ⟨l, -, hl, hl'⟩ :=
      exists_le_castSucc_and_succ_le_and_ne γ (Fin.zero_le i.castSucc) (Ne.symm hne)
    exact hl' (h l (by rintro rfl; exact hl.not_gt Fin.castSucc_lt_succ))
  · by_contra hne
    obtain ⟨l, hl, -, hl'⟩ := exists_le_castSucc_and_succ_le_and_ne γ (Fin.le_last i.succ) hne
    exact hl' (h l (by rintro rfl; exact hl.not_gt Fin.castSucc_lt_succ))

end Fin
