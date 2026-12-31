/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# Riemann sums over a grid and over its blocks

A grid of `M * N` steps splits into `N` blocks of `M` steps. A sum of weights against the
increments of a sequence `g` over the blocks is a sum over the fine grid, with weights that are
constant on every block, since the increments of `g` telescope inside a block.

## Main results

* `Finset.sum_range_mul_sub_div_mul_sub`: a fine Riemann sum minus a coarse one as a single sum
  over the fine grid.
-/

public section

namespace Finset

/-- **A fine Riemann sum minus a coarse one.** The sum of `x i` against the increments of `g` over
`M * N` steps, minus the sum of `w n` against the increments of `g` over the `N` blocks of `M`
steps, is the fine sum with the weights `x i - w (i / M)`. -/
theorem sum_range_mul_sub_div_mul_sub {R : Type*} [NonUnitalNonAssocRing R] (M N : ℕ)
    (x w g : ℕ → R) :
    ∑ i ∈ range (M * N), (x i - w (i / M)) * (g (i + 1) - g i) =
      ∑ i ∈ range (M * N), x i * (g (i + 1) - g i) -
        ∑ n ∈ range N, w n * (g (M * (n + 1)) - g (M * n)) := by
  simp_rw [sub_mul, sum_sub_distrib]
  congr 1
  rw [sum_range_mul_eq_sum_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  have hdiv : ∀ k ∈ range M, w ((M * n + k) / M) * (g (M * n + k + 1) - g (M * n + k)) =
      w n * (g (M * n + (k + 1)) - g (M * n + k)) := fun k hk ↦ by
    rw [Nat.mul_add_div (Nat.zero_lt_of_lt (mem_range.1 hk)), Nat.div_eq_of_lt (mem_range.1 hk),
      add_zero, add_assoc]
  rw [sum_congr rfl hdiv, ← mul_sum, sum_range_sub fun k ↦ g (M * n + k), add_zero, mul_add_one]

end Finset
