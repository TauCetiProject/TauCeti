/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Exchanging a vector into a linearly independent family

A nonzero vector in the span of a linearly independent family over a commutative ring without zero
divisors can replace some member of the family without losing linear independence
(`LinearIndependent.exists_update_of_mem_span`). Mathlib's `LinearIndependent.update` is the version
for a given member, with a condition on its coefficient.
-/

public section

/-- **Exchange lemma for families.** A nonzero vector `x` in the span of a linearly independent
family `v` over a commutative ring without zero divisors can replace some member of `v`: the new
family is linearly independent. -/
theorem LinearIndependent.exists_update_of_mem_span {R M ι : Type*} [CommRing R] [NoZeroDivisors R]
    [AddCommGroup M] [Module R M] [DecidableEq ι] {v : ι → M} (hv : LinearIndependent R v) {x : M}
    (hx : x ∈ Submodule.span R (Set.range v)) (hx₀ : x ≠ 0) :
    ∃ i, LinearIndependent R (Function.update v i x) := by
  obtain ⟨l, hl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hx
  obtain ⟨i, hi⟩ : ∃ i, l i ≠ 0 := by
    by_contra! h
    exact hx₀ (by rw [← hl, Finsupp.ext (g := 0) h, Finsupp.sum_zero_index])
  refine ⟨i, hv.update i x ⟨1, one_mem _, l, mem_nonZeroDivisors_of_ne_zero hi, ?_⟩⟩
  rw [one_smul, Finsupp.linearCombination_apply, hl]
