/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import TauCeti.LinearAlgebra.LinearIndependent.NonnegCombination

/-!
# Multisets of indices of a linearly independent family

This file complements the uniqueness results for nonnegative integer combinations of a linearly
independent family in `TauCeti.LinearAlgebra.LinearIndependent.NonnegCombination`, which are
stated for lists of indices. For a family `v` linearly independent over a semiring `R` of
characteristic zero, two lists of indices have the same sum of vectors if and only if they are
permutations of each other (`LinearIndependent.sum_map_eq_sum_map_iff`). So a multiset of indices,
a list up to order, is determined by the sum of its vectors. A finite set of indices is determined
by the sum of its vectors as soon as `R` is nontrivial: the sum is the linear combination of `v`
with the indicator of the set, whose coefficients are `0` and `1`.

## Main results

* `LinearIndependent.injective_multiset_map_sum`: multisets of indices with equal sums of vectors
  are equal, over a semiring of characteristic zero.
* `LinearIndependent.injective_finset_sum`: finite sets of indices with equal sums of vectors are
  equal, over any nontrivial semiring.

## References

* S. Lang, *Algebra*, Graduate Texts in Mathematics 211, Springer, 2002, Chapter III, §4.
-/

public section

namespace LinearIndependent

variable {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {v : ι → M}

/-- **A multiset of indices is determined by the sum of its vectors**, for a linearly independent
family over a semiring of characteristic zero: two lists of indices with the same sum of vectors
are permutations of each other (`LinearIndependent.sum_map_eq_sum_map_iff`). -/
theorem injective_multiset_map_sum [CharZero R] (hv : LinearIndependent R v) :
    Function.Injective fun s : Multiset ι ↦ (s.map v).sum := by
  rintro ⟨l₁⟩ ⟨l₂⟩ h
  exact Multiset.coe_eq_coe.mpr (hv.sum_map_eq_sum_map_iff.mp (by simpa using h))

/-- **A finite set of indices is determined by the sum of its vectors**, for a linearly
independent family over a nontrivial semiring: the sum of `v` over `s` is the linear combination
of `v` with the indicator `∑ i ∈ s, single i 1` of `s`, which determines `s`
(`Finsupp.sum_single_one_injective`). -/
theorem injective_finset_sum [Nontrivial R] (hv : LinearIndependent R v) :
    Function.Injective fun s : Finset ι ↦ ∑ i ∈ s, v i := by
  have h : (fun s : Finset ι ↦ ∑ i ∈ s, v i) =
      Finsupp.linearCombination R v ∘ fun s ↦ ∑ i ∈ s, Finsupp.single i 1 := by
    funext s
    simp [map_sum]
  exact h ▸ Function.Injective.comp hv Finsupp.sum_single_one_injective

end LinearIndependent
