/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Linear independence of families with disjoint supports

Let `R` be a ring without zero divisors. Let `v j : X → R` be a family of functions.
If each `v j` is nonzero at some point, and distinct members have disjoint supports,
then the family `v` is linearly independent over `R`.

## Main declarations

* `TauCeti.linearIndependent_of_disjoint_supports`: a family of functions with nonempty,
  pairwise disjoint supports is linearly independent.

## References

* None. The proof uses only the definition of linear independence.
-/

public section

namespace TauCeti

/-- A family `v : J → X → R` over a ring `R` without zero divisors is linearly independent.
The hypotheses are: each `v j` is nonzero at some point `x`, and for `j ≠ j'`, the value
`v j' x` vanishes at every point `x` where `v j x` is nonzero. -/
theorem linearIndependent_of_disjoint_supports {R X J : Type*} [Ring R] [NoZeroDivisors R]
    (v : J → X → R) (hne : ∀ j, ∃ x, v j x ≠ 0)
    (hdisj : ∀ j j' x, j ≠ j' → v j x ≠ 0 → v j' x = 0) :
    LinearIndependent R v := by
  rw [linearIndependent_iff]
  intro l hl
  refine Finsupp.ext fun i => ?_
  simp only [FunLike.coe_zero, Pi.zero_apply]
  by_cases hi : i ∈ l.support
  · obtain ⟨x, hx⟩ := hne i
    have e := congrFun hl x
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e
    have h0 : ∀ b ∈ l.support, b ≠ i → l b * v b x = 0 := fun b _ hb => by
      rw [hdisj i b x (Ne.symm hb) hx, mul_zero]
    rw [Finset.sum_eq_single i h0 (fun h => absurd hi h)] at e
    exact (mul_eq_zero.mp e).resolve_right hx
  · by_contra hne0
    exact hi (Finsupp.mem_support_iff.mpr hne0)

end TauCeti
