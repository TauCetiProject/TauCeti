/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base

/-!
# Bases with a single simple root

Let `P` be a root pairing over a commutative ring of characteristic zero whose base has a single
simple root `α`. A root `β` is an integer multiple `n α`, its coroot is an integer multiple
`m α^∨`, and `⟨β, β^∨⟩ = 2` gives `n m = 1`. So the roots are `α` and `-α`, and `P` is reduced.

## Main results

* `RootPairing.Base.eq_or_eq_reflectionPerm_of_support_eq_singleton`: the roots are `α` and `-α`.
* `RootPairing.Base.isReduced_of_support_eq_singleton`: the pairing is reduced.
-/

public section

open Set

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} {b : P.Base}

/-- **In semisimple rank one the roots are `α` and `-α`**: if a root pairing over a
commutative ring of characteristic zero has a base with a single simple root `αᵢ`, every root is
`αᵢ` or `-αᵢ`. -/
theorem eq_or_eq_reflectionPerm_of_support_eq_singleton {i : ι} (h : b.support = {i}) (j : ι) :
    j = i ∨ j = P.reflectionPerm i i := by
  have hj := b.root_mem_span_int j
  rw [h, Finset.coe_singleton, image_singleton, Submodule.mem_span_singleton] at hj
  obtain ⟨n, hn⟩ := hj
  have hj' := b.coroot_mem_span_int j
  rw [h, Finset.coe_singleton, image_singleton, Submodule.mem_span_singleton] at hj'
  obtain ⟨m, hm⟩ := hj'
  -- `⟨αⱼ, αⱼ^∨⟩ = 2` for `αⱼ = n αᵢ` and `αⱼ^∨ = m αᵢ^∨`
  have h2 : m * (n * 2) = 2 := by
    have h2 := P.root_coroot_two j
    rw [← hn, ← hm, map_zsmul, map_zsmul, LinearMap.smul_apply, P.root_coroot_two i, zsmul_eq_mul,
      zsmul_eq_mul] at h2
    exact_mod_cast h2
  have h1 : n * m = 1 := mul_right_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0)
    (by rw [mul_comm n m, mul_assoc, h2, one_mul])
  rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one m h1) with rfl | rfl
  · exact .inl (P.root.injective (by rw [← hn, one_smul]))
  · exact .inr (P.root.injective (by
      rw [root_reflectionPerm, reflection_apply_self, ← hn, neg_one_smul]))

/-- **A root pairing of semisimple rank one is reduced**: this holds for a root pairing over a
commutative ring of characteristic zero that has a base with a single simple root. -/
theorem isReduced_of_support_eq_singleton {i : ι} (h : b.support = {i}) : P.IsReduced where
  eq_or_eq_neg j k _ := by
    rcases eq_or_eq_reflectionPerm_of_support_eq_singleton h j with rfl | rfl <;>
    rcases eq_or_eq_reflectionPerm_of_support_eq_singleton h k with rfl | rfl <;>
    simp [root_reflectionPerm, reflection_apply_self]

end RootPairing.Base
