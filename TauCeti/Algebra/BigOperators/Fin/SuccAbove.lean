/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Finset.PartialSum
import Mathlib.Algebra.BigOperators.Fin

/-!
# Prefix sums of a tuple with a coordinate deleted

The tuple `x ∘ p.succAbove` is `x : Fin (n + 1) → M` with the coordinate `p` deleted. If `x p = 0`,
its prefix sums are those of `x`, shifted by one position past `p`. So a condition on all prefix
sums of points with `x p = 0`, for instance of points on a facet of a simplex, passes to the points
with the coordinate `p` deleted.

## Main results

* `TauCeti.prefixSum_comp_succAbove`: the prefix sums of `x ∘ p.succAbove` when `x p = 0`.
-/

public section

open Finset

namespace TauCeti

/-- Deleting a zero coordinate `p` of a tuple shifts the prefix sums past `p` by one position. -/
theorem prefixSum_comp_succAbove {M : Type*} [AddCommMonoid M] {n : ℕ} {x : Fin (n + 1) → M}
    {p : Fin (n + 1)} (hp : x p = 0) (k : ℕ) :
    prefixSum k (x ∘ p.succAbove) = prefixSum (if k ≤ p then k else k + 1) x := by
  rw [prefixSum_def, prefixSum_def, sum_filter, sum_filter, Fin.sum_univ_succAbove _ p, hp,
    ite_self, zero_add]
  refine sum_congr rfl fun i _ ↦ if_congr ?_ rfl rfl
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega

end TauCeti
