/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Nearest points in sets of real numbers

Two points at the same least distance from a real number have no point of the set strictly
between them (`TauCeti.forall_notMem_between_of_abs_sub_eq`).
-/

public section

namespace TauCeti

/-- Two points at the same least distance from `x` have no point of the set strictly between
them. -/
theorem forall_notMem_between_of_abs_sub_eq {S : Set ℝ} {a b x : ℝ}
    (ha : ∀ t ∈ S, |a - x| ≤ |t - x|) (heq : |b - x| = |a - x|) :
    ∀ z ∈ S, ¬ (min a b < z ∧ z < max a b) := by
  intro z hz hzab
  refine (ha z hz).not_gt ?_
  -- `x` is the midpoint of `a` and `b`, so `z` is closer to `x` than `a`.
  have hx (hab : a ≠ b) : 2 * x = a + b := by
    rcases abs_eq_abs.1 heq with h | h
    · exact absurd (by linarith) hab
    · linarith
  rcases lt_trichotomy a b with hlt | rfl | hlt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hzab
    have := hx hlt.ne
    rw [abs_of_neg (show a - x < 0 by linarith), abs_sub_lt_iff]
    constructor <;> linarith [hzab.1, hzab.2]
  · rw [min_self, max_self] at hzab
    exact absurd (hzab.1.trans hzab.2) (lt_irrefl a)
  · rw [min_eq_right hlt.le, max_eq_left hlt.le] at hzab
    have := hx hlt.ne'
    rw [abs_of_pos (show 0 < a - x by linarith), abs_sub_lt_iff]
    constructor <;> linarith [hzab.1, hzab.2]

end TauCeti
