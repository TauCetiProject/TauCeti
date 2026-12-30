/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# Partitions grouped by their number of parts

A partition of `n` has at most `n` parts, so a sum over the partitions of `n` of a power
`a ^ ℓ(μ)`, with `ℓ(μ)` the number of parts of `μ`, is a polynomial in `a` of degree at most `n`,
whose coefficients count the partitions of `n` with a given number of parts
(`Nat.Partition.sum_pow_card_parts`).
-/

public section

open Finset

namespace Nat.Partition

/-- Grouping the partitions of `n` by their number `j` of parts: `∑_μ a ^ ℓ(μ) = ∑_j p_j(n) a ^ j`,
where `p_j(n)` is the number of partitions of `n` into `j` parts. -/
theorem sum_pow_card_parts {R : Type*} [Semiring R] (a : R) (n : ℕ) :
    ∑ p : n.Partition, a ^ p.parts.card =
      ∑ j ∈ range (n + 1), (#{p : n.Partition | p.parts.card = j} : R) * a ^ j := by
  rw [← sum_fiberwise_of_maps_to' (t := range (n + 1)) (g := fun p : n.Partition ↦ p.parts.card)
    (fun p _ ↦ mem_range.2 (Nat.lt_succ_of_le p.card_parts_le)) (a ^ ·)]
  simp only [sum_const, nsmul_eq_mul]

end Nat.Partition
