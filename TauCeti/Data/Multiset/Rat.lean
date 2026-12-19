/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Rat
import Mathlib.Tactic.LinearCombination

/-!
# Sums of multisets of rationals whose denominators divide their multiplicities

A multiset of rationals in which the denominator of each element divides the multiplicity of that
element has an integral sum. The condition is sharp: the multiset `{1/2}` has sum `1/2`, whereas
`{1/2, 1/2}` has sum `1`. Such multisets occur as the slope multisets of isocrystals, where
the sum of the slopes is the degree.

## Main results

* `Multiset.exists_sum_eq_intCast_of_den_dvd_count`: if `q.den ∣ s.count q` for every `q ∈ s`,
  then the sum of the multiset `s` of rationals is an integer.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §1.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021).
-/

public section

namespace Multiset

/-- **Integrality of the sum of a multiset of rationals whose denominators divide their
multiplicities**: if `q.den ∣ s.count q` for each `q ∈ s`, then `s.sum` is an integer. -/
theorem exists_sum_eq_intCast_of_den_dvd_count (s : Multiset ℚ)
    (h : ∀ q ∈ s, q.den ∣ s.count q) : ∃ z : ℤ, s.sum = z := by
  have key : ∀ q ∈ s.toFinset, ∃ z : ℤ, s.count q • q = z := by
    intro q hq
    obtain ⟨m, hm⟩ := h q (Multiset.mem_toFinset.mp hq)
    refine ⟨m * q.num, ?_⟩
    rw [hm]
    simp only [nsmul_eq_mul, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    linear_combination (m : ℚ) * Rat.den_mul_eq_num q
  choose! z hz using key
  refine ⟨∑ q ∈ s.toFinset, z q, ?_⟩
  rw [Finset.sum_multiset_count, Int.cast_sum]
  exact Finset.sum_congr rfl hz

end Multiset

end
