/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Basic
import Mathlib.Order.Fin.Basic

/-!
# Chains from segments joined at their ends

Segments `i < m`, each running from a start point `γs i` to an end point `γe i`, where each
segment ends where the next one starts, form a single chain `γ 0, γ 1, …, γ m` of `m + 1` points
in which segment `i` runs from `γ i` to `γ (i + 1)`. This is how a broken trajectory is assembled
from its levels.

## Main results

* `Fin.exists_chain_of_endpoints`: segments joined at their ends, the first starting at `x₀` and
  the last ending at `x₁`, form a chain `x₀ = γ 0, …, γ m = x₁`.
* `Fin.apply_castSucc_eq_zero_and_apply_succ_eq_last`: if all steps of a chain but one are constant,
  this step goes from the first point to the last.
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

/-- If consecutive points of a chain are equal except at the `i`-th step, then this step goes from
the first point to the last. -/
theorem apply_castSucc_eq_zero_and_apply_succ_eq_last {α : Type*} {m : ℕ} {γ : Fin (m + 1) → α}
    {i : Fin m} (h : ∀ j ≠ i, γ j.castSucc = γ j.succ) :
    γ i.castSucc = γ 0 ∧ γ i.succ = γ (Fin.last m) := by
  have h₀ (j : Fin (m + 1)) : j ≤ i.castSucc → γ j = γ 0 := by
    induction j using Fin.induction with
    | zero => exact fun _ ↦ rfl
    | succ j hj =>
      intro hji
      have hlt : j < i := Fin.castSucc_lt_castSucc_iff.1 (Fin.castSucc_lt_succ.trans_le hji)
      exact (h j hlt.ne).symm.trans (hj (Fin.castSucc_le_castSucc_iff.2 hlt.le))
  have h₁ (j : Fin (m + 1)) : i.succ ≤ j → γ j = γ (Fin.last m) := by
    induction j using Fin.reverseInduction with
    | last => exact fun _ ↦ rfl
    | cast j hj =>
      intro hij
      have hlt : i < j := Fin.castSucc_lt_castSucc_iff.1 (Fin.castSucc_lt_succ.trans_le hij)
      exact (h j hlt.ne').trans (hj (Fin.succ_le_succ_iff.2 hlt.le))
  exact ⟨h₀ _ le_rfl, h₁ _ le_rfl⟩

end Fin
