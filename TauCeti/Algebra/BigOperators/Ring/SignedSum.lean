/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel

/-!
# Sums of a constant with signs

A constant `c` summed over a finite set `s`, with a minus sign at the members of a second set `t`,
gives `(#s - 2 #(s ∩ t)) c`. For `c = 1` this is the eigenvalue of the adjacency matrix of the
hypercube at the Walsh character of `t`.

## Main statements

* `Finset.sum_ite_mem_neg`: `∑ i ∈ s, (if i ∈ t then -c else c) = (#s - 2 #(s ∩ t)) c`.
-/

public section

namespace Finset

/-- Summing `-c` over the elements of `s` in `t` and `c` over the others gives
`(#s - 2 #(s ∩ t)) c`. -/
theorem sum_ite_mem_neg {ι R : Type*} [DecidableEq ι] [NonAssocRing R] (s t : Finset ι) (c : R) :
    ∑ i ∈ s, (if i ∈ t then -c else c) = (#s - 2 * #(s ∩ t)) * c := by
  have h (i : ι) : (if i ∈ t then -c else c) = c - ((if i ∈ t then c else 0) +
      if i ∈ t then c else 0) := by
    split_ifs <;> abel
  simp only [h, sum_sub_distrib, sum_add_distrib, sum_ite_mem, sum_const, nsmul_eq_mul, sub_mul,
    two_mul, add_mul]

end Finset
