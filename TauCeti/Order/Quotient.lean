/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Quotient
public import Mathlib.Order.UpperLower.Fibration

/-!
# Quotients of partial orders whose projection is a fibration

Mathlib orders the quotient of a preorder by an equivalence relation as a quotient in the category
of preorders: `⟦x⟧ ≤ ⟦y⟧` when `x` and `y` are joined by a chain of steps that go up in the order or
stay inside a class. In general the chains cannot be shortened, and the quotient of a partial order
is only a preorder.

Suppose that comparisons can be lifted along the projection: if `x ≤ y` and `y ≈ y'`, then `x' ≤ y'`
for some `x' ≈ x`. Equivalently, the projection is a fibration for the order relations
(`Quotient.fibration_mk_iff`). Then `⟦x⟧ ≤ ⟦y⟧` holds exactly when some element of the class of `x`
lies below `y` (`Quotient.mk_le_mk_iff_of_fibration`), and the quotient of a well-founded partial
order is again a partial order (`Quotient.partialOrderOfFibration`): if two classes are comparable
in both directions, then a minimal element of one of them also belongs to the other one.

This applies to the orbits of a group of order automorphisms, and also to the projection from a
Coxeter group to the double cosets of standard parabolic subgroups, for which the classes are not
orbits of order automorphisms.
-/

public section

open Relation

namespace Quotient

variable {α : Type*} {s : Setoid α}

/-- The projection to a quotient is a fibration for the order relations exactly when each comparison
`x ≤ y` can be lifted to each element equivalent to `y`. -/
theorem fibration_mk_iff [Preorder α] :
    Fibration (· ≤ ·) (· ≤ ·) (Quotient.mk s) ↔
      ∀ ⦃x y y' : α⦄, x ≤ y → y ≈ y' → ∃ x' ≤ y', x' ≈ x := by
  refine ⟨fun h x y y' hxy hy ↦ ?_, fun h y q hq ↦ ?_⟩
  · obtain ⟨x', hx', he⟩ := h (a := y') (b := ⟦x⟧) (Quotient.sound hy ▸ mk_monotone hxy)
    exact ⟨x', hx', Quotient.exact he⟩
  · induction q using Quotient.inductionOn with | h x
    suffices ∃ x' ≤ y, x' ≈ x from this.imp fun _ hx' ↦ ⟨hx'.1, Quotient.sound hx'.2⟩
    -- Shorten a chain from `x` to `y` from its lower end.
    induction le_def.mp hq using TransGen.head_induction_on with
    | single hxy => exact hxy.elim (⟨_, ·, refl _⟩) (⟨y, le_rfl, symm ·⟩)
    | head hxz hzy ih =>
      obtain ⟨z', hz', hz⟩ := ih (le_def.mpr hzy)
      rcases hxz with hxz | hxz
      · obtain ⟨x', hx', hx⟩ := h hxz (symm hz)
        exact ⟨x', hx'.trans hz', hx⟩
      · exact ⟨z', hz', _root_.trans hz (symm hxz)⟩

/-- If the projection is a fibration, then the class of `x` lies below the class of `y` exactly when
some element equivalent to `x` lies below `y`. -/
theorem mk_le_mk_iff_of_fibration [LE α]
    (h : Fibration (· ≤ ·) (· ≤ ·) (Quotient.mk s)) {x y : α} :
    (⟦x⟧ : Quotient s) ≤ ⟦y⟧ ↔ ∃ x' ≤ y, x' ≈ x := by
  refine ⟨fun hxy ↦ ?_, fun ⟨x', hx', he⟩ ↦
    Quotient.sound he ▸ le_def.mpr (.single (.inl hx'))⟩
  obtain ⟨x', hx', he⟩ := h hxy
  exact ⟨x', hx', Quotient.exact he⟩

/-- **The quotient of a well-founded partial order is a partial order** if its projection is a
fibration for the order relations. -/
@[instance_reducible]
def partialOrderOfFibration [PartialOrder α] [WellFoundedLT α]
    (h : Fibration (· ≤ ·) (· ≤ ·) (Quotient.mk s)) : PartialOrder (Quotient s) where
  le_antisymm p q hpq hqp := by
    -- Lift the two comparisons below a minimal element `y` of the class `q`.
    obtain ⟨y, rfl, hy⟩ := wellFounded_lt.has_min {y : α | ⟦y⟧ = q} q.exists_rep
    obtain ⟨x, hxy, rfl⟩ := h hpq
    obtain ⟨y', hy'x, hy'⟩ := h hqp
    have he : y' = y := ((hy'x.trans hxy).eq_or_lt).resolve_right (hy y' hy')
    exact congrArg _ (hxy.antisymm (he ▸ hy'x))

/-- The order relation of `Quotient.partialOrderOfFibration` is that of the quotient preorder. -/
@[simp]
theorem partialOrderOfFibration_le_iff [PartialOrder α] [WellFoundedLT α]
    (h : Fibration (· ≤ ·) (· ≤ ·) (Quotient.mk s)) {p q : Quotient s} :
    @LE.le _ (partialOrderOfFibration h).toLE p q ↔ p ≤ q :=
  Iff.rfl

end Quotient
