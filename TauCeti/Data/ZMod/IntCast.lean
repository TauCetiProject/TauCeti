/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Integers read in `ZMod p`

Three facts about the cast of integers into `ZMod p`. Bézout's identity `c q + d p = 1`, read in
`ZMod p`, says that `c` is an inverse of `q` (`ZMod.intCast_mul_intCast_eq_one`). Weighting each
point `j ∈ ZMod p` by `j`, the weighted sum of the differences `f (j - d) - f j` of an
integer-valued `f` is `d` times the total of `f` (`ZMod.sum_intCast_sub_mul`). A nonzero integer
of absolute value less than `p` stays nonzero in `ZMod p` (`ZMod.intCast_ne_zero_of_natAbs_lt`).
-/

public section

namespace ZMod

variable {p : ℕ}

/-- Bézout's identity `c q + d p = 1`, read in `ZMod p`: `c q = 1`. -/
theorem intCast_mul_intCast_eq_one {c d q : ℤ} (h : c * q + d * p = 1) :
    (c : ZMod p) * q = 1 := by
  simpa using congrArg ((↑) : ℤ → ZMod p) h

/-- Weighting each point `j` by `j ∈ ZMod p`, the weighted sum of `f (j - d) - f j` is `d` times
the total of `f`. -/
theorem sum_intCast_sub_mul [NeZero p] (d : ZMod p) (f : ZMod p → ℤ) :
    ∑ j, ((f (j - d) : ZMod p) - f j) * j = d * ∑ j, (f j : ZMod p) := by
  have h : ∑ j, (f (j - d) : ZMod p) * j = ∑ j, (f j : ZMod p) * (j + d) :=
    Fintype.sum_equiv (Equiv.subRight d) _ _ fun j ↦ by simp
  simp only [sub_mul, Finset.sum_sub_distrib, h, mul_add, Finset.sum_add_distrib,
    add_sub_cancel_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- A nonzero integer of absolute value less than `p` is nonzero in `ZMod p`. -/
theorem intCast_ne_zero_of_natAbs_lt {n : ℤ} (hn : n ≠ 0) (hp : n.natAbs < p) :
    (n : ZMod p) ≠ 0 := fun h ↦ hn <| Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
  ((intCast_zmod_eq_zero_iff_dvd _ _).mp h) (by simpa using hp)

end ZMod
