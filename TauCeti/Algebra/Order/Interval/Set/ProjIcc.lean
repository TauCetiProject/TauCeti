/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.Order.Group.Lattice

/-!
# Rescaling before the projection to `[-1, 1]`

Rescaling a point by a factor `c ∈ [0, 1]` changes its projection to `[-1, 1]` by at most `1 - c`,
whatever the size of the point (`Set.abs_projIcc_sub_projIcc_mul_le`).
-/

public section

namespace Set

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {c : R}

/-- Rescaling by `c ∈ [0, 1]` moves the projection to `[-1, 1]` by at most `1 - c`. -/
theorem abs_projIcc_sub_projIcc_mul_le (hc : 0 ≤ c) (hc1 : c ≤ 1) (a : R) :
    |(projIcc (-1) 1 (neg_le_self zero_le_one) a : R) -
      projIcc (-1) 1 (neg_le_self zero_le_one) (c * a)| ≤ 1 - c := by
  simp only [coe_projIcc]
  have h0 {a : R} (ha : 0 ≤ a) : |max (-1) (min 1 a) - max (-1) (min 1 (c * a))| ≤ 1 - c := by
    have hca : 0 ≤ c * a := mul_nonneg hc ha
    have hle : c * a ≤ a := mul_le_of_le_one_left ha hc1
    rw [max_eq_right (le_min (by linarith) (by linarith)),
      max_eq_right (le_min (by linarith) (by linarith)),
      abs_of_nonneg (sub_nonneg.2 (min_le_min_left _ hle))]
    rcases le_total 1 a with h | h
    · have : c ≤ min 1 (c * a) := le_min hc1 (le_mul_of_one_le_right hc h)
      linarith [min_le_left 1 a]
    · rw [min_eq_right h, min_eq_right (hle.trans h)]
      nlinarith
  rcases le_total 0 a with ha | ha
  · exact h0 ha
  · have hodd (b : R) : max (-1) (min 1 (-b)) = -max (-1) (min 1 b) := by
      simpa only [min_comm] using (TauCeti.neg_sup_neg_inf zero_le_one b).symm
    have := h0 (neg_nonneg.2 ha)
    rwa [mul_neg, hodd, hodd, neg_sub_neg, abs_sub_comm] at this

end Set
