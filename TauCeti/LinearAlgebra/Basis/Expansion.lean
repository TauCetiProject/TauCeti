/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
import TauCeti.LinearAlgebra.Finsupp.LinearCombination

/-!
# Expanding a vector in a basis over a finite set of indices

A vector `x` is the sum of `b.coord l x • b l` over any finite set `T` of indices containing the
support of its coordinates in the basis `b`. Mathlib's `Module.Basis.sum_repr` is the case of a
finite index type and `T = univ`.

## Main results

* `Module.Basis.sum_coord_smul_of_support_subset`: `∑ l ∈ T, b.coord l x • b l = x` when the
  coordinates of `x` vanish outside `T`.
-/

public section

namespace Module.Basis

variable {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- A vector is the sum of its coordinates times the basis vectors over any finite set of indices
containing the support of its coordinates. -/
theorem sum_coord_smul_of_support_subset (b : Basis ι R M) {x : M} {T : Finset ι}
    (h : (b.repr x).support ⊆ T) : ∑ l ∈ T, b.coord l x • b l = x := by
  simp only [coord_apply]
  rw [← Finset.sum_coe_sort, ← Finsupp.linearCombination_eq_sum_coe_of_support_subset h,
    b.linearCombination_repr]

end Module.Basis
