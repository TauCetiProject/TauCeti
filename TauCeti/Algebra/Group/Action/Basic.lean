/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs

/-!
# Basic identities for group actions

## Main results

* `IsScalarTower.of_commMagma`: for a commutative product, scalars that commute
  with left multiplication also commute with right multiplication.
* `TauCeti.smul_smul_eq_mul_mul_inv_smul_smul`: acting by `g` carries the action of `n` to the
  action of the conjugate `g * n * g⁻¹`.
-/

public section

/-- For a commutative product, scalar compatibility in the second variable implies
compatibility in the first. Unlike `IsScalarTower.of_commMonoid`, this applies to
nonassociative products. -/
theorem IsScalarTower.of_commMagma (R A : Type*) [CommMagma A] [SMul R A]
    [SMulCommClass R A A] : IsScalarTower R A A where
  smul_assoc r x y := by
    rw [smul_eq_mul, smul_eq_mul, mul_comm (r • x), mul_smul_comm, mul_comm y]

namespace TauCeti

/-- In any group action, acting by `g` carries the action of `n` to the action of the conjugate
`g * n * g⁻¹`: the point `g • n • a` is `(g * n * g⁻¹) • g • a`. -/
theorem smul_smul_eq_mul_mul_inv_smul_smul {G Ω : Type*} [Group G] [MulAction G Ω] (g n : G)
    (a : Ω) : g • n • a = (g * n * g⁻¹) • g • a := by
  rw [smul_smul, smul_smul, inv_mul_cancel_right]

end TauCeti
