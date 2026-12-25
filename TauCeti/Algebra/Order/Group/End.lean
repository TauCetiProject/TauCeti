/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Order.Group.End
import Mathlib.Order.Iterate

/-!
# Relation automorphisms as permutations, and torsion-freeness of order automorphisms

Mathlib makes the relation automorphisms `r ≃r r` a group, with multiplication given by
composition. This file records that forgetting to the underlying permutation, `RelIso.toEquiv`,
preserves the identity (`RelIso.toEquiv_one`) and multiplication (`RelIso.toEquiv_mul`). Together
with `RelIso.toEquiv_injective`, this turns an identity between the underlying permutations into
an identity between the automorphisms.

The group `α ≃o α` of order automorphisms of a linear order is torsion-free
(`OrderIso.instIsMulTorsionFree`): two commuting order automorphisms with the same `n`-th power,
`n ≠ 0`, are equal. It passes to every subgroup of `α ≃o α`.
-/

public section

namespace RelIso

variable {α : Type*} {r : α → α → Prop}

/-- The permutation underlying the identity automorphism is the identity permutation. -/
@[simp]
theorem toEquiv_one : (1 : r ≃r r).toEquiv = (1 : Equiv.Perm α) :=
  rfl

/-- The permutation underlying a product of automorphisms is the product of their permutations. -/
@[simp]
theorem toEquiv_mul (e₁ e₂ : r ≃r r) :
    (e₁ * e₂).toEquiv = (e₁.toEquiv * e₂.toEquiv : Equiv.Perm α) :=
  rfl

end RelIso

namespace OrderIso

/-- The group of order automorphisms of a linear order is torsion-free. -/
instance instIsMulTorsionFree {α : Type*} [LinearOrder α] : IsMulTorsionFree (α ≃o α) where
  eq_of_pow_eq_pow_of_commute n hn f g hfg h := by
    have key (e : α ≃o α) : ⇑(e ^ n) = e^[n] := hom_coe_pow _ RelIso.coe_one RelIso.coe_mul e n
    ext t
    have hc : Function.Commute f g := fun s ↦ congr($hfg.eq s)
    rw [← hc.iterate_pos_eq_iff_map_eq f.monotone g.strictMono (Nat.pos_of_ne_zero hn), ← key,
      ← key, h]

end OrderIso
