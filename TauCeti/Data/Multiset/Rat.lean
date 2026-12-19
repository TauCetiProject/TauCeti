/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.BigOperators
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Int.Cast.Lemmas

/-!
# Sums of multisets whose multiples by the multiplicities lie in a submonoid

If `s.count a • a` lies in an additive submonoid `S` for each `a ∈ s`, then the sum of the
multiset `s` lies in `S`. For multisets of rationals and the submonoid of integers, this says that
`s.sum` is an integer when each `s.count q * q` is. The hypothesis cannot be dropped: the multiset
`{1/2}` has sum `1/2`, whereas `{1/2, 1/2}` has sum `1`. Such multisets occur as the slope
multisets of isocrystals, where the sum of the slopes is the degree.

## Main results

* `AddSubmonoid.multiset_sum_mem_of_count_nsmul_mem`: if `s.count a • a ∈ S` for every `a ∈ s`,
  then `s.sum ∈ S`.
* `Multiset.exists_sum_eq_intCast_of_count_mul_eq_intCast`: for a multiset `s` of rationals, if
  each `s.count q * q` is an integer, then `s.sum` is an integer.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §1.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021).
-/

public section

open Multiset

namespace AddSubmonoid

/-- **The sum of a multiset lies in an additive submonoid** if each multiple `s.count a • a`
of an element of `s` by its multiplicity does. -/
theorem multiset_sum_mem_of_count_nsmul_mem {M : Type*} [AddCommMonoid M] [DecidableEq M]
    (S : AddSubmonoid M) (s : Multiset M) (h : ∀ a ∈ s, s.count a • a ∈ S) : s.sum ∈ S := by
  rw [Finset.sum_multiset_count]
  exact S.sum_mem fun a ha => h a (Multiset.mem_toFinset.mp ha)

end AddSubmonoid

namespace Multiset

/-- **Integrality of the sum of a multiset of rationals**: if `s.count q * q` is an integer for
each `q ∈ s`, then `s.sum` is an integer. -/
theorem exists_sum_eq_intCast_of_count_mul_eq_intCast (s : Multiset ℚ)
    (h : ∀ q ∈ s, ∃ z : ℤ, (s.count q : ℚ) * q = z) : ∃ z : ℤ, s.sum = z := by
  obtain ⟨z, hz⟩ := (AddMonoidHom.mrange (Int.castAddHom ℚ)).multiset_sum_mem_of_count_nsmul_mem s
    fun q hq => by
      obtain ⟨z, hz⟩ := h q hq
      exact ⟨z, by simpa [nsmul_eq_mul] using hz.symm⟩
  exact ⟨z, hz.symm⟩

end Multiset

end
