/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Basic

/-!
# Nonvanishing of Hom or the first extension group

For two objects of an abelian category, record whether a nonzero morphism
or first extension exists. These pairs can be used as generators of a
relation on a family of objects, independently of the chosen representatives.
-/

public section

namespace CategoryTheory

open Abelian

universe t v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{t} C]

/-- A nonzero morphism or first extension from one object to another. -/
def homExtStep (X Y : C) : Prop :=
  (∃ f : X ⟶ Y, f ≠ 0) ∨ ∃ x : Ext.{t} X Y 1, x ≠ 0

/-- Unfold a step into its two possible witnesses. -/
theorem homExtStep_iff (X Y : C) :
    homExtStep.{t} X Y ↔ (∃ f : X ⟶ Y, f ≠ 0) ∨ ∃ x : Ext.{t} X Y 1, x ≠ 0 :=
  Iff.rfl

/-- Nonvanishing in degrees zero or one is invariant under isomorphisms in both slots. -/
theorem Iso.homExtStep_congr {X Y X' Y' : C} (e : X ≅ X') (f : Y ≅ Y') :
    homExtStep.{t} X Y ↔ homExtStep.{t} X' Y' := by
  unfold homExtStep
  simp only [← nontrivial_iff_exists_ne]
  exact or_congr (e.homCongr f).nontrivial_congr
    (TauCeti.extAddEquivOfIso e f 1).toEquiv.nontrivial_congr

/-- Absence of a step means vanishing in degrees zero and one. -/
theorem not_homExtStep_iff (X Y : C) :
    ¬homExtStep.{t} X Y ↔ (∀ f : X ⟶ Y, f = 0) ∧ ∀ x : Ext.{t} X Y 1, x = 0 := by
  simp only [homExtStep_iff, not_or, not_exists, ne_eq, not_not]

end CategoryTheory
