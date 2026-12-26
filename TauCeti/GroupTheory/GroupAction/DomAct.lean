/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.DomAct.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Domain actions on function semirings

The domain action preserves pointwise addition and multiplication, so it acts by semiring
endomorphisms. Pulling this action back along the double-opposite map gives right translation
on functions on a monoid. The action is opt-in, to avoid ambiguity with the pointwise action
on the codomain.

The domain action of a group on functions on a finite type permutes the arguments, so it does not
change the product of the values (`DomMulAct.prod_smul_apply`). So the product of the values may be
computed on any function in an orbit (`TauCeti.DomMulAct.prod_quotient_out_eq`).
-/

public section

namespace DomMulAct

/-- The domain action on semiring-valued functions preserves their semiring structure. -/
instance instMulSemiringAction {M X R : Type*} [Monoid M] [MulAction M X] [Semiring R] :
    MulSemiringAction (DomMulAct M) (X → R) :=
  { (inferInstance : DistribMulAction (DomMulAct M) (X → R)),
    (inferInstance : MulDistribMulAction (DomMulAct M) (X → R)) with }

/-- **The domain action of a group permutes the arguments**, so it does not change a product over
them: `∏ₐ φ ((c • f) a) = ∏ₐ φ (f a)`. -/
theorem prod_smul_apply {G α β M : Type*} [Group G] [MulAction G α] [Fintype α] [CommMonoid M]
    (c : Gᵈᵐᵃ) (f : α → β) (φ : β → M) : ∏ a, φ ((c • f) a) = ∏ a, φ (f a) := by
  simp only [smul_apply]
  exact Fintype.prod_equiv (MulAction.toPerm (mk.symm c)) _ _ fun a ↦ by
    rw [MulAction.toPerm_apply]

end DomMulAct

namespace TauCeti

/-- **A product over the arguments depends only on the orbit of the function**: the representative
`Quotient.out` of an orbit of the domain action has the same product of values as any function `f`
in the orbit. -/
theorem DomMulAct.prod_quotient_out_eq {G α β M : Type*} [Group G] [MulAction G α] [Fintype α]
    [CommMonoid M] {f : α → β} {ω : MulAction.orbitRel.Quotient Gᵈᵐᵃ (α → β)}
    (h : Quotient.mk (MulAction.orbitRel Gᵈᵐᵃ (α → β)) f = ω) (φ : β → M) :
    ∏ a, φ (ω.out a) = ∏ a, φ (f a) := by
  obtain ⟨c, rfl⟩ := MulAction.exists_smul_out_eq h
  exact (_root_.DomMulAct.prod_smul_apply c ω.out φ).symm

/-- Right translation on functions: `(h • f) g = f (g * h)`.

Enable this with `attribute [local instance] rightRegularMulSemiringAction`; it is not a
global instance because functions also carry the pointwise action on their values. -/
abbrev rightRegularMulSemiringAction (M R : Type*) [Monoid M] [Semiring R] :
    MulSemiringAction M (M → R) :=
  MulSemiringAction.compHom (M → R)
    { toFun := fun h ↦ DomMulAct.mk (MulOpposite.op h)
      map_one' := rfl
      map_mul' := fun _ _ ↦ by simp only [MulOpposite.op_mul, DomMulAct.mk_mul] }

attribute [local instance] rightRegularMulSemiringAction

/-- Right translation evaluates a function at the right translate of its argument. -/
@[simp] theorem rightRegularMulSemiringAction_smul_apply
    {M R : Type*} [Monoid M] [Semiring R] (h : M) (f : M → R) (g : M) :
    (h • f) g = f (g * h) := (rfl)

/-- Right translation commutes with pointwise scalar multiplication. -/
instance rightRegularSMulCommClass {M R S : Type*} [Monoid M] [Semiring R] [SMul S R] :
    SMulCommClass M S (M → R) where
  smul_comm _ _ _ := rfl

end TauCeti
