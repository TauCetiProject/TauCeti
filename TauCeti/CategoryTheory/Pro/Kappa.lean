/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Pro.Basic
public import Mathlib.CategoryTheory.Comma.CardinalArrow
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.SetTheory.Cardinal.Order
import Mathlib.SetTheory.Cardinal.Basic

/-!
# Bounded pro-objects

For a category `C` and a cardinal `κ`, `HasKappaSmallPresentation` asks for a small
cofiltered presentation with lifted arrow count strictly below `κ`. The full subcategory
of such pro-objects is `ProKappa`. Membership is invariant under isomorphism and monotone
in the cutoff. A constant object belongs exactly when the cutoff exceeds one.

For an uncountable strong limit cardinal `κ`, the intended application is to describe
`κ`-small affinoid pro-étale spaces over a `κ`-small affinoid perfectoid space using the
bounded pro-category of its affinoid étale site. This file does not prove that comparison.

## References

* Peter Scholze, *Étale cohomology of diamonds*, Proposition 7.10 and the description
  of `Pro_κ` on p. 33, https://arxiv.org/abs/1709.07343.
-/

public section

open CategoryTheory Cardinal

namespace TauCeti.PerfectoidSpace

universe v u

variable {C : Type u} [Category.{v} C] {κ : Cardinal.{v + 1}}

/-- A pro-object has a `κ`-small presentation if it is isomorphic to the pro-object
of a small cofiltered diagram whose lifted total arrow count is strictly below `κ`. -/
def HasKappaSmallPresentation (κ : Cardinal.{v + 1}) : ObjectProperty (Pro C) :=
  fun Z ↦ ∃ (I : Type v) (_ : SmallCategory I) (_ : IsCofiltered I) (D : I ⥤ C),
    lift.{v + 1} #(Σ i j : I, i ⟶ j) < κ ∧ Nonempty (Z ≅ Pro.mk D)

/-- Membership amounts to a presentation by a diagram with fewer than `κ` arrows. -/
theorem hasKappaSmallPresentation_iff (Z : Pro C) :
    HasKappaSmallPresentation κ Z ↔
      ∃ (I : Type v) (_ : SmallCategory I) (_ : IsCofiltered I) (D : I ⥤ C),
        lift.{v + 1} #(Σ i j : I, i ⟶ j) < κ ∧ Nonempty (Z ≅ Pro.mk D) :=
  Iff.rfl

/-- Isomorphic pro-objects admit presentations with the same bound. -/
instance : (HasKappaSmallPresentation (C := C) κ).IsClosedUnderIsomorphisms where
  of_iso e h := by
    obtain ⟨I, i, c, D, hD, ⟨a⟩⟩ := h
    exact ⟨I, i, c, D, hD, ⟨e.symm ≪≫ a⟩⟩

/-- Increasing the cardinal bound preserves membership. -/
theorem HasKappaSmallPresentation.mono {κ' : Cardinal.{v + 1}} (h : κ ≤ κ') :
    HasKappaSmallPresentation (C := C) κ ≤ HasKappaSmallPresentation κ' := by
  rintro Z ⟨I, i, c, D, hD, e⟩
  exact ⟨I, i, c, D, hD.trans_le h, e⟩

/-- The full subcategory of pro-objects admitting a `κ`-small presentation. -/
-- The abbreviation lets the full subcategory instances apply directly.
abbrev ProKappa (κ : Cardinal.{v + 1}) (C : Type u) [Category.{v} C] :=
  (HasKappaSmallPresentation (C := C) κ).FullSubcategory

variable {I : Type v} [SmallCategory I]

/-- A small cofiltered diagram with lifted total arrow count strictly below `κ`
presents an object of `ProKappa κ C`. -/
theorem HasKappaSmallPresentation.of_diagram [IsCofiltered I] (D : I ⥤ C)
    (h : lift.{v + 1} #(Σ i j : I, i ⟶ j) < κ) :
    HasKappaSmallPresentation κ (Pro.mk D) :=
  ⟨I, inferInstance, inferInstance, D, h, ⟨Iso.refl _⟩⟩

/-- A `κ`-small presentation requires `1 < κ`, so cutoffs zero and one are impossible. -/
theorem HasKappaSmallPresentation.one_lt {Z : Pro C} (h : HasKappaSmallPresentation κ Z) :
    1 < κ := by
  obtain ⟨J, _, _, _, hJ, _⟩ := (hasKappaSmallPresentation_iff Z).1 h
  have : Nonempty J := IsCofiltered.nonempty
  have hA : HasCardinalLT (Arrow J) κ := by
    apply (hasCardinalLT_iff_of_equiv (Arrow.equivSigma J) κ).2
    rw [HasCardinalLT, lift_id'.{v, v + 1} κ]
    exact hJ
  have hobj := hasCardinalLT_of_hasCardinalLT_arrow hA
  rw [HasCardinalLT, lift_id'.{v, v + 1} κ] at hobj
  exact lt_of_le_of_lt (one_le_lift_iff.2 (Cardinal.one_le_iff_ne_zero.2 (mk_ne_zero J))) hobj

/-- A constant pro-object has a `κ`-small presentation if and only if `1 < κ`. -/
@[simp]
theorem HasKappaSmallPresentation.const_iff (X : C) :
    HasKappaSmallPresentation κ (Pro.const.obj X) ↔ 1 < κ := by
  refine ⟨fun h ↦ h.one_lt, fun h ↦ ?_⟩
  refine ⟨PUnit.{v + 1}, inferInstance, inferInstance, (Functor.const _).obj X, ?_,
    ⟨(Pro.mkConstIso (I := PUnit.{v + 1}) X).symm⟩⟩
  have : Nonempty (Σ i j : PUnit.{v + 1}, i ⟶ j) := ⟨⟨PUnit.unit, PUnit.unit, 𝟙 _⟩⟩
  have : Subsingleton (Σ i j : PUnit.{v + 1}, i ⟶ j) := by
    constructor
    rintro ⟨⟨⟩, ⟨⟩, a⟩ ⟨⟨⟩, ⟨⟩, b⟩
    rw [Subsingleton.elim a b]
  rw [mk_eq_one, lift_one]
  exact h

/-- Every constant pro-object has a `2`-small presentation. -/
theorem HasKappaSmallPresentation.const_two (X : C) :
    HasKappaSmallPresentation 2 (Pro.const.obj X) :=
  (HasKappaSmallPresentation.const_iff X).2 Cardinal.one_lt_two

end TauCeti.PerfectoidSpace
