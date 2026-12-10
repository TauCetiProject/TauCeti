/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import TauCeti.Data.Finsupp.Multiset

/-!
# Multisets of indices of a linearly independent family

The sum of the vectors `v i` over a multiset `s` of indices is `∑ᵢ (count i s) • v i`, a linear
combination whose coefficients are the multiplicities. So for a family `v` linearly independent
over a semiring `R` of characteristic zero, a multiset of indices is determined by the sum of its
vectors. For a finite set of indices the coefficients are `0` and `1`, so there it suffices that
`R` is nontrivial.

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
family over a semiring of characteristic zero: the sum of `v` over a multiset `s` is
`∑ᵢ (count i s) • v i`, whose coefficients are the multiplicities. -/
theorem injective_multiset_map_sum [CharZero R] (hv : LinearIndependent R v) :
    Function.Injective fun s : Multiset ι ↦ (s.map v).sum := by
  classical
  intro s t hst
  set u := s.toFinset ∪ t.toFinset
  have hsum {s : Multiset ι} (hs : s.toFinset ⊆ u) :
      (s.map v).sum = ∑ i ∈ u, (s.count i : R) • v i := by
    rw [Finset.sum_multiset_map_count, Finset.sum_subset hs fun i _ hi ↦ by
      rw [Multiset.count_eq_zero.mpr (by simpa using hi), zero_smul]]
    exact Finset.sum_congr rfl fun i _ ↦ (Nat.cast_smul_eq_nsmul R _ _).symm
  have h := linearIndependent_iff'ₛ.mp hv u _ _
    ((hsum Finset.subset_union_left).symm.trans (hst.trans (hsum Finset.subset_union_right)))
  refine Multiset.ext.mpr fun i ↦ ?_
  by_cases hi : i ∈ u
  · exact Nat.cast_injective (h i hi)
  · simp only [u, Finset.mem_union, Multiset.mem_toFinset, not_or] at hi
    rw [Multiset.count_eq_zero.mpr hi.1, Multiset.count_eq_zero.mpr hi.2]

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
