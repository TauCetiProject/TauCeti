/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Weighted means of vectors of equal squared norm

If a positive weighted mean of vectors `vᵢ : κ → R`, all of the same squared norm `∑ j, vᵢ j ^ 2`
as `w`, equals `w`, then every `vᵢ` equals `w`. Over a linearly ordered commutative ring this is
the identity `∑ aᵢ ‖vᵢ - w‖² = 0`. It is the sphere step in Behrend-type constructions of sets
without solutions to linear equations.

## Main results

* `TauCeti.eq_of_sum_mul_eq_of_sum_sq_eq`
-/

public section

open Finset

namespace TauCeti

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Equality case for weighted means on a sphere.** If `b w = ∑ aᵢ vᵢ` with positive weights `aᵢ`
summing to `b`, and every `vᵢ` has the same squared norm as `w`, then every `vᵢ` equals `w`:
indeed `∑ aᵢ ‖vᵢ - w‖² = 0`. -/
theorem eq_of_sum_mul_eq_of_sum_sq_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → R} (ha : ∀ i, 0 < a i) {v : ι → κ → R} {w : κ → R}
    (hv : ∀ i, ∑ j, v i j ^ 2 = ∑ j, w j ^ 2) (h : ∀ j, ∑ i, a i * v i j = (∑ i, a i) * w j) :
    ∀ i, v i = w := by
  have h1 (i : ι) : ∑ j, (v i j - w j) ^ 2 = 2 * ∑ j, w j ^ 2 - 2 * ∑ j, w j * v i j := by
    have := hv i
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum, mul_comm (v i _)]
    linarith
  have hzero : ∑ i, a i * ∑ j, (v i j - w j) ^ 2 = 0 := by
    have hc : ∑ i, a i * ∑ j, w j * v i j = ∑ j, w j * ∑ i, a i * v i j := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    calc ∑ i, a i * ∑ j, (v i j - w j) ^ 2
        = 2 * ((∑ i, a i) * ∑ j, w j ^ 2) - 2 * ∑ i, a i * ∑ j, w j * v i j := by
          rw [sum_mul]
          simp only [h1, mul_sub, sum_sub_distrib, mul_sum]
          congr 1 <;> exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = 0 := by simp only [hc, h, mul_left_comm (w _), ← mul_sum, ← sq]; ring
  intro i
  have hi := (sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (ha i).le (sum_nonneg fun j _ => sq_nonneg (v i j - w j))).1 hzero i (mem_univ _)
  have hs := (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (v i j - w j)).1
    ((mul_eq_zero.1 hi).resolve_left (ha i).ne')
  exact funext fun j => sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (hs j (mem_univ _)))

end TauCeti
