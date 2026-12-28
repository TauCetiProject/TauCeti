/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import TauCeti.Order.Grade.Rank.GenFun
public import TauCeti.Order.Partition.Grade

import TauCeti.Combinatorics.Enumerative.Stirling.Setoid
import TauCeti.Data.Setoid.Finite
import TauCeti.Order.Grade.Height

/-!
# The rank-generating function of the partition lattice

The partitions of a set with `n` elements, ordered by refinement, are graded by `n` minus the number
of parts. There are `S(n, j)` of them with `j` parts, where `S(n, j)` is the Stirling number of the
second kind `Nat.stirlingSecond n j`, so the partition lattice has `S(n, n - k)` elements of grade
`k` and its rank-generating function is `∑ k ≤ n, S(n, n - k) X ^ k`. This file proves this for the
partitions `Finpartition s` of a finite set `s` and for the equivalence relations `Setoid α` on a
finite type `α`.

The term for `k = n` is `S(n, 0) X ^ n`. It vanishes for `n ≥ 1`, in accordance with the partition
lattice having rank `n - 1`, and it is the only term for `n = 0`, where there is one partition.

## Main results

* `TauCeti.rankGenFun_setoid`: the rank-generating function of the lattice of equivalence relations
  on a finite type.
* `TauCeti.rankGenFun_finpartition`: the rank-generating function of the lattice of partitions of a
  finite set.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Cambridge University Press,
  2012, §3.1, p. 281, and Example 3.10.4, (3.35).
* The Lean development <https://github.com/AxiomMath/EnumerativeCombinatorics> by Colin Defant, at
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0). `TauCeti.rankGenFun_finpartition`
  is adapted from its `EnumerativeCombinatorics.rankGenFun_finpartition`, in
  `EnumerativeCombinatorics/Poset/RankExamples.lean`, which treats the partitions of `Fin n` for
  `n ≥ 1`.
-/

public section

open Finset Polynomial

namespace TauCeti

variable (R : Type*) [Semiring R]

/-- The rank-generating function of the lattice of equivalence relations on a type with `n`
elements is `∑ k ≤ n, S(n, n - k) X ^ k`, where `S` denotes the Stirling numbers of the second kind.

It holds for every grading by `ℕ` with minimal elements in grade zero; the only one is
`Setoid.instGradeMinOrderNat`. -/
@[simp]
theorem rankGenFun_setoid (α : Type*) [Fintype (Setoid α)] [g : GradeMinOrder ℕ (Setoid α)] :
    rankGenFun R (Setoid α) =
      ∑ k ∈ range (Nat.card α + 1),
        C (Nat.stirlingSecond (Nat.card α) (Nat.card α - k) : R) * X ^ k := by
  have : Finite α := Setoid.finite_iff.1 (Finite.of_fintype (Setoid α))
  obtain rfl : g = Setoid.instGradeMinOrderNat := Subsingleton.elim _ _
  simp only [rankGenFun_def, Setoid.grade_eq]
  rw [Setoid.sum_apply_card_quotient α fun j ↦ (X : R[X]) ^ (Nat.card α - j), ← sum_range_reflect]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [Nat.add_sub_cancel, Nat.sub_sub_self (mem_range_succ_iff.1 hk), nsmul_eq_mul, C_eq_natCast]

/-- The rank-generating function of the lattice of partitions of a finite set `s` with `n` elements
is `∑ k ≤ n, S(n, n - k) X ^ k`, where `S` denotes the Stirling numbers of the second kind.

It holds for every grading by `ℕ` with minimal elements in grade zero; the only one is
`Finpartition.instGradeMinOrderNat`. -/
@[simp]
theorem rankGenFun_finpartition {α : Type*} [DecidableEq α] (s : Finset α)
    [GradeMinOrder ℕ (Finpartition s)] :
    rankGenFun R (Finpartition s) =
      ∑ k ∈ range (#s + 1), C (Nat.stirlingSecond #s (#s - k) : R) * X ^ k := by
  have := Fintype.ofFinite (Setoid s)
  rw [rankGenFun_congr R (Finpartition.equivSetoidCoe s), rankGenFun_setoid,
    Nat.card_eq_fintype_card, Fintype.card_coe]

end TauCeti
