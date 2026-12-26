/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.List.Zip
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Units.Equiv
import TauCeti.Data.List.Zip

/-!
# Steps of the partial products of a word

The partial products of a word `w` in a group, started at `x`, are the entries of the list
`w.scanl (· * ·) x`, and the steps of this path are its consecutive pairs. In a finite group, the
number of steps from `z` to `z * s`, summed over all starting points `x`, does not depend on `z`: it
is the number of occurrences of `s` in `w`.

## Main results

* `List.sum_count_consecutivePairs_scanl_mul`, `List.sum_count_consecutivePairs_scanl_add`: over all
  starting points in a finite group, the paths of partial products (sums) of a word `w` step from
  `z` to `z * s` (`z + s`) as many times as `s` occurs in `w`.
-/

public section

namespace List

/-- For a word `w` in a finite group, the paths of partial products `x, x w₁, x w₁ w₂, …` step from
`z` to `z * s` as many times, over all starting points `x`, as `s` occurs in `w`: each occurrence of
`s` gives this step for exactly one `x`. -/
@[to_additive
/-- For a word `w` in a finite additive group, the paths of partial sums `x, x + w₁, x + w₁ + w₂, …`
step from `z` to `z + s` as many times, over all starting points `x`, as `s` occurs in `w`: each
occurrence of `s` gives this step for exactly one `x`. -/]
theorem sum_count_consecutivePairs_scanl_mul {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (z s : G) (w : List G) :
    ∑ x, (w.scanl (· * ·) x).consecutivePairs.count (z, z * s) = w.count s := by
  induction w with
  | nil => simp [consecutivePairs]
  | cons a t ih =>
    have hshift := Equiv.sum_comp (Equiv.mulRight a)
      fun x ↦ (t.scanl (· * ·) x).consecutivePairs.count (z, z * s)
    simp only [Equiv.coe_mulRight, ih] at hshift
    simp only [consecutivePairs_scanl_cons, count_cons, Finset.sum_add_distrib, hshift]
    congr 1
    rw [Finset.sum_eq_single z (by simp +contextual) (by simp)]
    simp

end List
