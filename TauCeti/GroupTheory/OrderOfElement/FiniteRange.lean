/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement

/-!
# Homomorphisms with finite range

A homomorphism `f` from a group to a monoid with finitely many values takes values of finite
order: the powers of `f x` are the values `f (x ^ n)`. The target need not be a group, nor
cancellative; this covers a linear representation `G →* Module.End k V` with finite image, whose
values `ρ g` then all satisfy `(ρ g) ^ n = 1` for some `n > 0`.
-/

public section

/-- A homomorphism from a group with finite range takes values of finite order. The target may
be any monoid. -/
@[to_additive /-- An additive homomorphism from an additive group with finite range takes values
of finite additive order. The target may be any additive monoid. -/]
theorem MonoidHom.isOfFinOrder_apply_of_finite_range {G M : Type*} [Group G] [Monoid M]
    (f : G →* M) (hf : (Set.range f).Finite) (x : G) : IsOfFinOrder (f x) := by
  rw [← f.coe_toHomUnits, Units.isOfFinOrder_val, ← finite_powers]
  refine (hf.preimage Units.val_injective.injOn).subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨x ^ n, by simp⟩
