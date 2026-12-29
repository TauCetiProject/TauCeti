/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.PowIterate
public import Mathlib.Algebra.Order.Group.End
import Mathlib.Order.Iterate

/-!
# Relation automorphisms as permutations, and powers of order automorphisms

Mathlib makes the relation automorphisms `r ≃r r` a group, with multiplication given by
composition. This file records that forgetting to the underlying permutation, `RelIso.toEquiv`,
preserves the identity (`RelIso.toEquiv_one`) and multiplication (`RelIso.toEquiv_mul`). Together
with `RelIso.toEquiv_injective`, this turns an identity between the underlying permutations into
an identity between the automorphisms. The `IsOneApplyEqSelf` and `IsMulApplyEqComp` instances for
`r ≃r r` make Mathlib's `FunLike.coe_pow_eq_iterate` apply: the `n`-th power of an automorphism is
its `n`-th iterate.

The group `α ≃o α` of order automorphisms of a linear order is torsion-free
(`OrderIso.instIsMulTorsionFree`): two commuting order automorphisms with the same `n`-th power,
`n ≠ 0`, are equal. It passes to every subgroup of `α ≃o α`.

An order automorphism of a linear order and its nonzero powers have the same fixed points
(`OrderIso.pow_apply_eq_self_iff` and `OrderIso.zpow_apply_eq_self_iff`).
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

/-- The identity automorphism acts as the identity. -/
instance : IsOneApplyEqSelf (r ≃r r) where

/-- The product of relation automorphisms acts by composition. -/
instance : IsMulApplyEqComp (r ≃r r) where

end RelIso

namespace OrderIso

variable {α : Type*} [LinearOrder α]

/-- The group of order automorphisms of a linear order is torsion-free. -/
instance instIsMulTorsionFree : IsMulTorsionFree (α ≃o α) where
  eq_of_pow_eq_pow_of_commute n hn f g hfg h := by
    ext t
    have hc : Function.Commute f g := fun s ↦ congr($hfg.eq s)
    rw [← hc.iterate_pos_eq_iff_map_eq f.monotone g.strictMono (Nat.pos_of_ne_zero hn),
      ← FunLike.coe_pow_eq_iterate, ← FunLike.coe_pow_eq_iterate, h]

/-- A nonzero natural power of an order automorphism of a linear order has the same fixed points as
the automorphism. -/
@[simp]
theorem pow_apply_eq_self_iff (e : α ≃o α) {n : ℕ} (hn : n ≠ 0) {x : α} :
    (e ^ n) x = x ↔ e x = x := by
  rw [FunLike.coe_pow_eq_iterate]
  simpa using (Function.Commute.id_right (f := e)).iterate_pos_eq_iff_map_eq e.monotone
    strictMono_id (Nat.pos_of_ne_zero hn) (x := x)

/-- A nonzero integer power of an order automorphism of a linear order has the same fixed points as
the automorphism. -/
@[simp]
theorem zpow_apply_eq_self_iff (e : α ≃o α) {n : ℤ} (hn : n ≠ 0) {x : α} :
    (e ^ n) x = x ↔ e x = x := by
  rcases Int.natAbs_eq n with h | h <;> rw [h]
  · rw [zpow_natCast, pow_apply_eq_self_iff _ (Int.natAbs_ne_zero.2 hn)]
  · rw [zpow_neg, zpow_natCast, ← pow_apply_eq_self_iff e (Int.natAbs_ne_zero.2 hn),
      ← (e ^ n.natAbs).apply_eq_iff_eq, RelIso.apply_inv_self, eq_comm]

end OrderIso
