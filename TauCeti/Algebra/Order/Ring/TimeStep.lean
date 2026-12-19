/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs

/-!
# Persistence of a time-step condition

A local existence theorem typically runs for times `T` with `2 C T b ≤ 1`, where `C ≥ 0` is a
constant and `b ≥ 0` a norm of the data. The condition persists when `C` and `b` are replaced by
smaller nonnegative values, whatever the sign of `T`. This is what lets one time step serve
smaller data and smaller constants.

## Main results

* `TauCeti.two_mul_mul_mul_le_one_of_le`: `2 C' T b ≤ 1` implies `2 C T a ≤ 1` for
  `0 ≤ C ≤ C'` and `0 ≤ a ≤ b`.
-/

public section

namespace TauCeti

variable {R : Type*} [Semiring R] [LinearOrder R] [IsOrderedRing R]

/-- **A time-step condition `2 C T b ≤ 1` persists for smaller `C ≥ 0` and `0 ≤ a ≤ b`**, for
every sign of `T`. -/
theorem two_mul_mul_mul_le_one_of_le {C C' T a b : R} (hC : 0 ≤ C) (hCC' : C ≤ C') (ha : 0 ≤ a)
    (hab : a ≤ b) (h : 2 * C' * T * b ≤ 1) : 2 * C * T * a ≤ 1 := by
  have h2 : (0 : R) ≤ 2 := zero_le_two
  rcases le_total 0 T with hT | hT
  · refine le_trans ?_ h
    gcongr
    exact mul_nonneg (mul_nonneg h2 (hC.trans hCC')) hT
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h2 hC) hT) ha).trans zero_le_one

end TauCeti
