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
# Relation automorphisms as permutations

Mathlib makes the relation automorphisms `r ≃r r` a group, with multiplication given by
composition. This file records that forgetting to the underlying permutation, `RelIso.toEquiv`,
preserves the identity (`RelIso.toEquiv_one`) and multiplication (`RelIso.toEquiv_mul`). Together
with `RelIso.toEquiv_injective`, this turns an identity between the underlying permutations into
an identity between the automorphisms.

An order automorphism of a linear order and its nonzero powers have the same fixed points
(`OrderIso.zpow_apply_eq_self_iff`).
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

/-- A nonzero power of an order automorphism of a linear order has the same fixed points as the
automorphism. -/
@[simp]
theorem zpow_apply_eq_self_iff {α : Type*} [LinearOrder α] (e : α ≃o α) {n : ℤ} (hn : n ≠ 0)
    {x : α} : (e ^ n) x = x ↔ e x = x := by
  have hpow (m : ℕ) (hm : 0 < m) : (e ^ m) x = x ↔ e x = x := by
    rw [hom_coe_pow (fun e : α ≃o α ↦ ⇑e) RelIso.coe_one RelIso.coe_mul e m]
    simpa using (Function.Commute.id_right (f := e)).iterate_pos_eq_iff_map_eq e.monotone
      strictMono_id hm (x := x)
  rcases Int.natAbs_eq n with h | h <;> rw [h]
  · rw [zpow_natCast, hpow _ (Int.natAbs_pos.2 hn)]
  · rw [zpow_neg, zpow_natCast, ← hpow _ (Int.natAbs_pos.2 hn),
      ← (e ^ n.natAbs).apply_eq_iff_eq, RelIso.apply_inv_self, eq_comm]

end OrderIso
