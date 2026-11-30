/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.GroupWithZero.Basic

/-!
# Lower bounds on the cardinality of a ring

A nontrivial ring with a square root of `-1` and an element outside `{0, 1}` has at least four
elements (`TauCeti.four_le_enatCard_of_sq_eq_neg_one`): if `-1 = 1` then `0, 1, x, x + 1` are
distinct, and otherwise `0, 1, -1, i` are. Both hypotheses are needed: `𝔽₃` has no square root
of `-1`, and `𝔽₂` has no element outside `{0, 1}`.

A root of `t² - t + 1` in a nontrivial ring supplies such an element
(`TauCeti.ne_zero_and_ne_one_of_sq_sub_add_one`).
-/

public section

namespace TauCeti

/-- In a nontrivial ring, a root of `t² - t + 1` lies outside `{0, 1}`. -/
theorem ne_zero_and_ne_one_of_sq_sub_add_one {R : Type*} [Ring R] [Nontrivial R] {ζ : R}
    (hζ : ζ ^ 2 - ζ + 1 = 0) : ζ ≠ 0 ∧ ζ ≠ 1 := by
  constructor <;> rintro rfl <;> simp at hζ

/-- A nontrivial ring with a square root of `-1` and an element outside `{0, 1}` has at least four
elements. -/
theorem four_le_enatCard_of_sq_eq_neg_one {R : Type*} [Ring R] [Nontrivial R] {i x : R}
    (hi : i ^ 2 = -1) (hx0 : x ≠ 0) (hx1 : x ≠ 1) : 4 ≤ ENat.card R := by
  classical
  -- Exhibit two distinct elements `a`, `b` outside `{0, 1}`.
  obtain ⟨a, b, ha0, ha1, hb0, hb1, hab⟩ :
      ∃ a b : R, a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧ a ≠ b := by
    rcases eq_or_ne (-1 : R) 1 with h | h
    · -- If `-1 = 1`, take `x` and `x + 1`.
      refine ⟨x, x + 1, hx0, hx1, fun h' => hx1 ((eq_neg_of_add_eq_zero_left h').trans h),
        fun h' => hx0 (by simpa using h'), fun h' => by simp at h'⟩
    · -- Otherwise take `-1` and `i`.
      refine ⟨-1, i, neg_ne_zero.2 one_ne_zero, h, fun h' => ?_, fun h' => h ?_, fun h' => h ?_⟩
      · simp [h'] at hi
      · simpa [h'] using hi.symm
      · simpa [← h'] using hi.symm
  have : ({0, 1, a, b} : Finset R).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [ha0.symm, hb0.symm]),
      Finset.card_insert_of_notMem (by simp [ha1.symm, hb1.symm]), Finset.card_pair hab]
  exact_mod_cast this ▸ Finset.card_le_enatCard ({0, 1, a, b} : Finset R)

end TauCeti

end
