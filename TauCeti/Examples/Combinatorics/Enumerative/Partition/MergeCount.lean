/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.Enumerative.Partition.MergeCount

/-!
# Regression examples: merge counts of the partitions of `2`

These examples evaluate `Nat.Partition.mergeCount` on the two partitions `(1, 1)` and `(2)` of
`2`, the coefficients of the monomial expansions `p_{(1,1)} = m_{(2)} + 2 m_{(1,1)}` and
`p_{(2)} = m_{(2)}`:

* `mergeCount (1, 1) (1, 1) = 2! = 2`: either part of `(1, 1)` may go to either part, as long as
  the two go to different parts;
* `mergeCount (2) (1, 1) = 0`, since `(1, 1)` does not dominate `(2)`: a part cannot be split;
* `mergeCount (2) (2) = 1! = 1`.
-/

open Nat.Partition
open TauCeti.Nat.Partition (ones ones_parts)

example : mergeCount (ones 2) (ones 2) = 2 := by
  rw [mergeCount_self]
  simp

example : mergeCount (indiscrete 2) (ones 2) = 0 := by
  by_contra h
  have h₂ := dominates_indiscrete_iff.mp (dominates_of_mergeCount_ne_zero h)
  have hcard := congrArg (fun μ : Nat.Partition 2 => μ.parts.card) h₂
  simp at hcard

example : mergeCount (indiscrete 2) (indiscrete 2) = 1 := by
  rw [mergeCount_self]
  simp
