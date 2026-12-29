/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Grade.RankGenFun
public import TauCeti.Order.UpperLower.Grade

/-!
# The rank-generating function of the lattice of lower sets of a finite poset

The lattice of lower sets of a finite poset is graded by cardinality, so its rank-generating
function is the sum of `X ^ |I|` over the lower sets `I`.

## Main results

* `TauCeti.rankGenFun_lowerSet`: the rank-generating function of the lattice of lower sets.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Cambridge University Press,
  2012, §3.1 (rank-generating functions) and §3.4 (the lattice of lower sets, graded by
  cardinality).
-/

public section

open Polynomial

namespace TauCeti

/-- The rank-generating function of the lattice of lower sets of a finite poset, graded by
cardinality, is the sum of `X ^ |I|` over the lower sets `I`. -/
theorem rankGenFun_lowerSet (R : Type*) [Semiring R] (α : Type*) [PartialOrder α] [Finite α]
    [Fintype (LowerSet α)] :
    rankGenFun R (LowerSet α) = ∑ I : LowerSet α, X ^ (I : Set α).ncard := by
  simp only [rankGenFun_def, LowerSet.grade_eq]

end TauCeti
