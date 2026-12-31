/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Additive order of a finitely supported family

For a family in an additive monoid, `Finsupp.addOrderOf_eq_lcm_of_support_subset` computes
its additive order on any finite set containing its support. This permits using the original
support after a change of coefficients that sends some nonzero values to zero.

## References

* Mathlib's `addOrderOf_dvd_iff_nsmul_eq_zero` and `Finset.lcm_dvd_iff` give the
  divisibility criteria for the two sides.
-/

public section

namespace Finsupp

/-- The order of a finitely supported family is the least common multiple of its
coordinate orders on any finite set containing its support. -/
-- This is not a simp lemma because the finite set is a choice.
theorem addOrderOf_eq_lcm_of_support_subset {ι : Type*} {M : Type*} [AddMonoid M] (f : ι →₀ M)
    (s : Finset ι) (h : f.support ⊆ s) :
    addOrderOf f = s.lcm fun i ↦ addOrderOf (f i) := by
  apply Nat.dvd_right_iff_eq.mp
  intro n
  rw [addOrderOf_dvd_iff_nsmul_eq_zero, Finset.lcm_dvd_iff]
  constructor
  · intro hn i _
    rw [addOrderOf_dvd_iff_nsmul_eq_zero]
    simpa only [smul_apply, zero_apply] using DFunLike.congr_fun hn i
  · intro hn
    ext i
    rw [smul_apply, zero_apply]
    by_cases hi : i ∈ s
    · exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (hn i hi)
    · have hzero : f i = 0 := notMem_support_iff.mp fun hi' ↦ hi (h hi')
      rw [hzero, smul_zero]

end Finsupp
