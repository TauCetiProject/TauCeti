/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Group.Action.Basic
import TauCeti.Logic.Function.Iterate

/-!
# Basic identities for group actions

## Main results

* `IsScalarTower.of_commMagma`: for a commutative product, scalars that commute
  with left multiplication also commute with right multiplication.
* `TauCeti.smulCommClass_of_isScalarTower`: commuting actions remain compatible after
  restriction along a scalar tower.
* `TauCeti.smul_smul_eq_mul_mul_inv_smul_smul`: acting by `g` carries the action of `n` to the
  action of the conjugate `g * n * g⁻¹`.
* `Function.Bijective.of_smul_iterate`: a self-map is bijective if a translate `g • f^[n]` of a
  positive iterate by a group action is.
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

/-- An action commuting with the action of `T` also commutes with scalars acting via `T`. -/
theorem smulCommClass_of_isScalarTower {R S : Type*} (T : Type*) {M : Type*}
    [SMul R M] [SMul S T] [SMul S M] [Monoid T] [MulAction T M]
    [IsScalarTower S T M] [SMulCommClass R T M] : SMulCommClass R S M where
  smul_comm r s m := by
    rw [← smul_one_smul T s m, smul_comm r, smul_one_smul]

/-- In any group action, acting by `g` carries the action of `n` to the action of the conjugate
`g * n * g⁻¹`: the point `g • n • a` is `(g * n * g⁻¹) • g • a`. -/
theorem smul_smul_eq_mul_mul_inv_smul_smul {G Ω : Type*} [Group G] [MulAction G Ω] (g n : G)
    (a : Ω) : g • n • a = (g * n * g⁻¹) • g • a := by
  rw [smul_smul, smul_smul, inv_mul_cancel_right]

end TauCeti

/-- A self-map `f` of a set with a group action is bijective if a translate `g • f^[n]` of a
positive iterate is. -/
theorem Function.Bijective.of_smul_iterate {G α : Type*} [Group G] [MulAction G α] {g : G}
    {f : α → α} {n : ℕ} (hn : n ≠ 0) (h : Bijective (g • f^[n])) : Bijective f := by
  have hcomp : g • f^[n] = (g • · : α → α) ∘ f^[n] := funext fun x ↦ by
    rw [Pi.smul_apply, comp_apply]
  rw [hcomp, (MulAction.bijective g).of_comp_iff'] at h
  exact h.of_iterate hn
