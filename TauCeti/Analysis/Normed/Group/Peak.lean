/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith

/-!
# Peaks of bounded functions

A peak is a point at which the norm of a function exceeds half its positive supremum norm.
A bounded nonzero function into a normed additive group has a peak, and its value there
bounds the norm everywhere up to a factor of two.
-/

public section

namespace TauCeti

/-- A peak has norm strictly greater than half the positive supremum norm. -/
def IsPeak {X E : Type*} [SeminormedAddCommGroup E] (F : X → E) (x : X) : Prop :=
  0 < sSup (Set.range fun y ↦ ‖F y‖) ∧ sSup (Set.range fun y ↦ ‖F y‖) / 2 < ‖F x‖

/-- A peak has positive supremum norm and exceeds half of it at the chosen point. -/
@[simp]
theorem isPeak_iff {X E : Type*} [SeminormedAddCommGroup E] {F : X → E} {x : X} :
    IsPeak F x ↔
      0 < sSup (Set.range fun y ↦ ‖F y‖) ∧ sSup (Set.range fun y ↦ ‖F y‖) / 2 < ‖F x‖ :=
  (Iff.rfl)

/-- A bounded nonzero function into a normed additive group has a peak. -/
theorem exists_isPeak_of_ne_zero {X E : Type*} [NormedAddCommGroup E] {F : X → E}
    (hbounded : ∃ M : ℝ, ∀ x, ‖F x‖ ≤ M) (hF : F ≠ 0) : ∃ x, IsPeak F x := by
  obtain ⟨M, hM⟩ := hbounded
  obtain ⟨x, hx⟩ : ∃ x, F x ≠ 0 := Function.ne_iff.mp hF
  have hne : (Set.range fun y ↦ ‖F y‖).Nonempty := ⟨‖F x‖, ⟨x, rfl⟩⟩
  have hbdd : BddAbove (Set.range fun y ↦ ‖F y‖) := ⟨M, by
    rintro _ ⟨x, rfl⟩
    exact hM x⟩
  have hpos : 0 < sSup (Set.range fun y ↦ ‖F y‖) := by
    exact (norm_pos_iff.mpr hx).trans_le (le_csSup hbdd ⟨x, rfl⟩)
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_lt_csSup hne (half_lt_self hpos)
  exact ⟨x, hpos, hx⟩

/-- The pointwise supremum norm bound on a function with a peak. -/
theorem IsPeak.norm_le {X E : Type*} [SeminormedAddCommGroup E] {F : X → E} {x : X}
    (hx : IsPeak F x) (y : X) : ‖F y‖ ≤ 2 * ‖F x‖ := by
  obtain ⟨hxpos, hxpeak⟩ := hx
  have hbdd : BddAbove (Set.range fun y ↦ ‖F y‖) := by
    by_contra h
    rw [csSup_of_not_bddAbove h] at hxpos
    simp at hxpos
  have hle : ‖F y‖ ≤ sSup (Set.range fun y ↦ ‖F y‖) := le_csSup hbdd ⟨y, rfl⟩
  linarith

/-- The value at a peak is nonzero. -/
theorem IsPeak.ne_zero {X E : Type*} [SeminormedAddCommGroup E] {F : X → E} {x : X}
    (hx : IsPeak F x) : F x ≠ 0 := by
  intro h
  have hp : 0 < ‖F x‖ := (div_pos hx.1 zero_lt_two).trans hx.2
  simp [h] at hp

end TauCeti
