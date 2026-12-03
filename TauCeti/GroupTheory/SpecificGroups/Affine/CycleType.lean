/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

/-!
# Cycle types of affine permutations

Using the action of `AffineGroup` and `Equiv.Perm.cycleType`,
`AffineGroup.cycleType_translation` computes the cycle type of a nonidentity
translation over a ring of prime cardinality.
-/

public section

namespace TauCeti.AffineGroup

/-- A nonidentity affine translation `g` over a ring of prime cardinality acts as a single
cycle of length `Fintype.card R`. See Lawrence–Venkatesh, §8.3, p. 42. -/
theorem cycleType_translation {R : Type*} [Ring R] [Fintype R] [DecidableEq R]
    (g : AffineGroup R) (hp : (Fintype.card R).Prime)
    (hright : g.right = 1) (hleft : g.left ≠ 1) :
    (MulAction.toPerm g : Equiv.Perm R).cycleType = {Fintype.card R} := by
  have hinl : SemidirectProduct.inl g.left = g := by
    simpa only [hright, map_one, mul_one] using SemidirectProduct.inl_left_mul_inr_right g
  have hb : g.left ^ Fintype.card R = 1 := by
    simpa only [Fintype.card_multiplicative] using (pow_card_eq_one (x := g.left))
  have hpow : g ^ Fintype.card R = 1 := by
    rw [← hinl, ← map_pow, hb, map_one]
  let ρ := MulAction.toPermHom (AffineGroup R) R
  have hρ : Function.Injective ρ := MulAction.toPerm_injective
  have hne : g ≠ 1 := by
    intro h
    have : g.left = 1 := by
      have := congrArg (fun x : AffineGroup R => x.left) h
      simpa using this
    exact hleft this
  have hord : orderOf (ρ g) = Fintype.card R := by
    let : Fact (Fintype.card R).Prime := ⟨hp⟩
    exact orderOf_eq_prime (by rw [← map_pow, hpow, map_one])
      ((map_ne_one_iff ρ hρ).mpr hne)
  have hcycle : (ρ g).IsCycle :=
    Equiv.Perm.isCycle_of_prime_order'' hp hord
  rw [← MulAction.toPermHom_apply, hcycle.cycleType, ← hcycle.orderOf, hord]

end TauCeti.AffineGroup
