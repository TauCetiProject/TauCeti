/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Cartesianization.Strict
public import Mathlib.CategoryTheory.Groupoid

/-!
# The category of cartesianizations

For a fixed diagram `F`, the objects are its pointwise right Kan extensions
with restriction strictly equal to `F`. Morphisms are natural transformations
over `F`. There is exactly one morphism between any two such extensions.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Definition 5.21 and Remark 5.22.
-/

@[expose] public section

open CategoryTheory Limits

universe u v w

namespace CategoryTheory.Cartesianization

variable {P : Type u} [PartialOrder P] [OrderTop P] {C : Type v} [Category.{w} C]

/-- A cartesianization with prescribed values on the principal upper sets. -/
@[ext]
structure Kart (F : P ⥤ C) where
  /-- The value on each nonempty upper set. -/
  diagram : Shape P ⥤ C
  /-- The pointwise universal property. -/
  isCartesianization : IsCartesianization diagram
  /-- The values at principal upper sets are the original diagram. -/
  restrict : inclusion P ⋙ diagram = F

namespace Kart

variable {F : P ⥤ C}

/-- Regard a cartesianization as a right extension. -/
def extension (A : Kart F) : (inclusion P).RightExtension F :=
  Functor.RightExtension.mk A.diagram (eqToHom A.restrict)

/-- The universal property makes any cartesianization terminal among all extensions. -/
noncomputable def isTerminalExtension (A : Kart F) : IsTerminal A.extension := by
  obtain ⟨G, hG, rfl⟩ := A
  exact hG.isPointwise.some.isUniversal

instance : Category (Kart F) where
  Hom A B := A.extension ⟶ B.extension
  id A := 𝟙 A.extension
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

noncomputable instance (A B : Kart F) : Unique (A ⟶ B) where
  default := B.isTerminalExtension.from A.extension
  uniq _ := B.isTerminalExtension.hom_ext _ _

instance : IsGroupoid (Kart F) where
  all_isIso _ := ⟨⟨default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- Each object is terminal, including when the diagram has many cartesianizations. -/
noncomputable def isTerminal (A : Kart F) : IsTerminal A := IsTerminal.ofUnique A

instance nonempty [Finite P] [HasPullbacks C] : Nonempty (Kart F) := by
  obtain ⟨G, hG, e⟩ := exists_isCartesianization F
  exact ⟨⟨G, hG, e⟩⟩

/-- Forget the prescribed restriction. -/
def forget (F : P ⥤ C) : Kart F ⥤ Shape P ⥤ C where
  obj A := A.diagram
  map {A B} f := (show A.extension ⟶ B.extension from f).left
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Every comparison is the identity upon restriction to the original diagram. -/
lemma forget_map_app {A B : Kart F} (f : A ⟶ B) (x : P) :
    ((forget F).map f).app (Shape.principal P x) =
      eqToHom (Functor.congr_obj (A.restrict.trans B.restrict.symm) x) := by
  have e := NatTrans.congr_app (CostructuredArrow.w
    (show A.extension ⟶ B.extension from f)) x
  change ((forget F).map f).app (Shape.principal P x) ≫ (eqToHom B.restrict).app x =
    (eqToHom A.restrict).app x at e
  exact (cancel_mono ((eqToHom B.restrict).app x)).mp (e.trans (by
    simp only [eqToHom_app]
    exact (eqToHom_trans _ _).symm))

end Kart

end CategoryTheory.Cartesianization
