/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.AssociatorTwist
import TauCeti.CategoryTheory.Monoidal.Ext

/-!
# Twisting the associator twice

Let `w` be a twist of the associator of a monoidal category `C` (`TauCeti.AssociatorTwist`). The
inverse automorphisms of `w` are a twist of the associator of the twisted category
(`TauCeti.AssociatorTwist.inverse`), and twisting by both gives back the monoidal category `C`: the
two monoidal structures on the same category are equal
(`TauCeti.AssociatorTwist.inverse_instMonoidalCategory`). The composite of the two equivalences
`TauCeti.AssociatorTwist.equivalence` is the identity on objects and morphisms, and for the inverse
twist it is monoidal, with identity structure morphisms
(`TauCeti.AssociatorTwist.doubleTwistMonoidal`).

## Main declarations

* `TauCeti.AssociatorTwist.inverse`: the inverse twist.
* `TauCeti.AssociatorTwist.inverse_instMonoidalCategory`: the inverse twist of the twist of `C` has
  the monoidal structure of `C`.
* `TauCeti.AssociatorTwist.doubleTwistEquivalence`: the underlying equivalence between `C` and any
  twist `w'` of the twist of `C` by `w`.
* `TauCeti.AssociatorTwist.doubleTwistMonoidal`: its functor is monoidal if `w' = w.inverse`.
* `TauCeti.AssociatorTwist.doubleTwistEquivalence_isMonoidal`: the equivalence is monoidal if
  `w' = w.inverse`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §2.3, for `Vec_G^ω`.
-/

public noncomputable section

open CategoryTheory MonoidalCategory

universe v u

namespace TauCeti.AssociatorTwist

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (w : AssociatorTwist C)

/-! ### The inverse twist -/

private theorem inverse_pentagon (W X Y Z : C) :
    (((α_ W X Y).hom ≫ (w.app W X Y).hom) ≫ (w.app W X Y).inv) ▷ Z ≫
        (((α_ W (X ⊗ Y) Z).hom ≫ (w.app W (X ⊗ Y) Z).hom) ≫ (w.app W (X ⊗ Y) Z).inv) ≫
          W ◁ (((α_ X Y Z).hom ≫ (w.app X Y Z).hom) ≫ (w.app X Y Z).inv) =
      (((α_ (W ⊗ X) Y Z).hom ≫ (w.app (W ⊗ X) Y Z).hom) ≫ (w.app (W ⊗ X) Y Z).inv) ≫
        ((α_ W X (Y ⊗ Z)).hom ≫ (w.app W X (Y ⊗ Z)).hom) ≫ (w.app W X (Y ⊗ Z)).inv := by
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, MonoidalCategory.pentagon]

/-- **The inverse twist**: the inverses of the automorphisms of a twist of the associator of `C` are
a twist of the associator of the twisted category. -/
def inverse : AssociatorTwist w.Twisted where
  app X Y Z := w.toTwisted.mapIso (w.app (w.ofTwisted.obj X) (w.ofTwisted.obj Y)
    (w.ofTwisted.obj Z)).symm
  -- The tensor product and the composition of the twisted category are those of `C`, and its
  -- associator is given by `associator_hom`.
  naturality f g h := by exact w.inv_naturality f g h
  pentagon W X Y Z := by exact w.inverse_pentagon W X Y Z
  app_unit X Y := by exact w.app_unit_inv X Y

@[simp]
theorem inverse_app_hom (X Y Z : w.Twisted) :
    (w.inverse.app X Y Z).hom = (w.app (w.ofTwisted.obj X) (w.ofTwisted.obj Y)
      (w.ofTwisted.obj Z)).inv := (rfl)

@[simp]
theorem inverse_app_inv (X Y Z : w.Twisted) :
    (w.inverse.app X Y Z).inv = (w.app (w.ofTwisted.obj X) (w.ofTwisted.obj Y)
      (w.ofTwisted.obj Z)).hom := (rfl)

/-- The associator of the inverse twist of the twisted category is that of `C`. -/
theorem inverse_associator_hom (X Y Z : C) :
    (α_ (w.inverse.toTwisted.obj (w.toTwisted.obj X)) (w.inverse.toTwisted.obj (w.toTwisted.obj Y))
      (w.inverse.toTwisted.obj (w.toTwisted.obj Z))).hom = (α_ X Y Z).hom := by
  have h : ((α_ X Y Z).hom ≫ (w.app X Y Z).hom) ≫ (w.app X Y Z).inv = (α_ X Y Z).hom := by
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact h

/-- The inverse of the associator of the inverse twist of the twisted category is that of `C`. -/
theorem inverse_associator_inv (X Y Z : C) :
    (α_ (w.inverse.toTwisted.obj (w.toTwisted.obj X)) (w.inverse.toTwisted.obj (w.toTwisted.obj Y))
      (w.inverse.toTwisted.obj (w.toTwisted.obj Z))).inv = (α_ X Y Z).inv := by
  have h : (w.app X Y Z).hom ≫ (w.app X Y Z).inv ≫ (α_ X Y Z).inv = (α_ X Y Z).inv :=
    Iso.hom_inv_id_assoc _ _
  exact h

/-- **Twisting by `w` and then by its inverse gives back `C`**: the monoidal structures are equal,
on the same category. -/
theorem inverse_instMonoidalCategory :
    (w.inverse.instMonoidalCategory : MonoidalCategory C) = ‹MonoidalCategory C› := by
  -- The two structures have the same tensor product and unitors, by definition.
  exact MonoidalCategory.toMonoidalCategoryStruct_inj.1 <|
    congrArg (fun a : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ≅ X ⊗ Y ⊗ Z ↦
      { ‹MonoidalCategory C›.toMonoidalCategoryStruct with associator := a })
      (funext fun X ↦ funext fun Y ↦ funext fun Z ↦ Iso.ext (w.inverse_associator_hom X Y Z))

/-! ### The monoidal equivalence -/

variable (w' : AssociatorTwist w.Twisted)

/-- The equivalence between `C` and a twist of the twisted category that is the identity on objects
and morphisms. It is exposed, as `equivalence` is, since the statements on its structure morphisms
identify its values with the objects of `C`. -/
@[expose, simps! functor inverse]
def doubleTwistEquivalence : C ≌ w'.Twisted := w.equivalence.trans w'.equivalence

/-- The unit of `doubleTwistEquivalence` is the identity on each object. -/
@[simp]
theorem doubleTwistEquivalence_unitIso_hom_app (X : C) :
    (w.doubleTwistEquivalence w').unitIso.hom.app X = 𝟙 X := by
  have h (e : C ≌ w.Twisted) (f : w.Twisted ≌ w'.Twisted) : (e.trans f).unitIso.hom.app X =
      e.unitIso.hom.app X ≫ e.inverse.map (f.unitIso.hom.app (e.functor.obj X)) := by simp
  -- The functors, the unit and the counit of `equivalence` are identities, by definition.
  exact (h w.equivalence w'.equivalence).trans (Category.id_comp (𝟙 X))

/-- The inverse of the unit of `doubleTwistEquivalence` is the identity on each object. -/
@[simp]
theorem doubleTwistEquivalence_unitIso_inv_app (X : C) :
    (w.doubleTwistEquivalence w').unitIso.inv.app X = 𝟙 X := by
  have h (e : C ≌ w.Twisted) (f : w.Twisted ≌ w'.Twisted) : (e.trans f).unitIso.inv.app X =
      e.inverse.map (f.unitIso.inv.app (e.functor.obj X)) ≫ e.unitIso.inv.app X := by simp
  exact (h w.equivalence w'.equivalence).trans (Category.id_comp (𝟙 X))

/-- The counit of `doubleTwistEquivalence` is the identity on each object. -/
@[simp]
theorem doubleTwistEquivalence_counitIso_hom_app (X : w'.Twisted) :
    (w.doubleTwistEquivalence w').counitIso.hom.app X = 𝟙 X := by
  have h (e : C ≌ w.Twisted) (f : w.Twisted ≌ w'.Twisted) : (e.trans f).counitIso.hom.app X =
      f.functor.map (e.counitIso.hom.app (f.inverse.obj X)) ≫ f.counitIso.hom.app X := by simp
  exact (h w.equivalence w'.equivalence).trans (Category.id_comp (𝟙 X))

/-- The inverse of the counit of `doubleTwistEquivalence` is the identity on each object. -/
@[simp]
theorem doubleTwistEquivalence_counitIso_inv_app (X : w'.Twisted) :
    (w.doubleTwistEquivalence w').counitIso.inv.app X = 𝟙 X := by
  have h (e : C ≌ w.Twisted) (f : w.Twisted ≌ w'.Twisted) : (e.trans f).counitIso.inv.app X =
      f.counitIso.inv.app X ≫ f.functor.map (e.counitIso.inv.app (f.inverse.obj X)) := by simp
  exact (h w.equivalence w'.equivalence).trans (Category.id_comp (𝟙 X))

private theorem double_associativity (X Y Z : C) :
    𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 ((X ⊗ Y) ⊗ Z) ≫ (α_ X Y Z).hom =
      (((α_ X Y Z).hom ≫ (w.app X Y Z).hom) ≫ (w.app X Y Z).inv) ≫
        X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 (X ⊗ Y ⊗ Z) := by
  simp

variable {w w'}

/-- If `w'` is the inverse of `w`, then the identity functor from `C` to the twist by `w` and then
by `w'` is monoidal, with identity structure morphisms. -/
@[implicit_reducible]
def doubleTwistMonoidal (h : w' = w.inverse) : (w.doubleTwistEquivalence w').functor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    -- The unit object, the tensor product and the unitors of the two twists are those of `C`, and
    -- the associator is given twice by `associator_hom`. So the fields are statements in `C`.
    { εIso := Iso.refl (𝟙_ C)
      μIso := fun X Y ↦ Iso.refl (X ⊗ Y : C)
      μIso_hom_natural_left := fun f Z ↦ by exact Functor.LaxMonoidal.μ_natural_left (𝟭 C) f Z
      μIso_hom_natural_right := fun Z f ↦ by exact Functor.LaxMonoidal.μ_natural_right (𝟭 C) Z f
      associativity := fun X Y Z ↦ by
        subst h
        exact w.double_associativity X Y Z
      left_unitality := fun X ↦ by exact Functor.LaxMonoidal.left_unitality (𝟭 C) X
      right_unitality := fun X ↦ by exact Functor.LaxMonoidal.right_unitality (𝟭 C) X }

/-- The unit comparison of `doubleTwistMonoidal` is the identity. -/
@[simp]
theorem doubleTwistMonoidal_ε (h : w' = w.inverse) :
    letI := doubleTwistMonoidal h
    Functor.LaxMonoidal.ε (w.doubleTwistEquivalence w').functor = 𝟙 (𝟙_ C) := (rfl)

/-- The tensor comparison of `doubleTwistMonoidal` is the identity. -/
@[simp]
theorem doubleTwistMonoidal_μ (h : w' = w.inverse) (X Y : C) :
    letI := doubleTwistMonoidal h
    Functor.LaxMonoidal.μ (w.doubleTwistEquivalence w').functor X Y = 𝟙 (X ⊗ Y) := (rfl)

/-- The inverse unit comparison of `doubleTwistMonoidal` is the identity. -/
@[simp]
theorem doubleTwistMonoidal_η (h : w' = w.inverse) :
    letI := doubleTwistMonoidal h
    Functor.OplaxMonoidal.η (w.doubleTwistEquivalence w').functor = 𝟙 (𝟙_ C) := (rfl)

/-- The inverse tensor comparison of `doubleTwistMonoidal` is the identity. -/
@[simp]
theorem doubleTwistMonoidal_δ (h : w' = w.inverse) (X Y : C) :
    letI := doubleTwistMonoidal h
    Functor.OplaxMonoidal.δ (w.doubleTwistEquivalence w').functor X Y = 𝟙 (X ⊗ Y) := (rfl)

/-- **`C` is monoidally equivalent to its twist by `w` and then by the inverse of `w`.** -/
theorem doubleTwistEquivalence_isMonoidal (h : w' = w.inverse) :
    letI := doubleTwistMonoidal h
    letI := (w.doubleTwistEquivalence w').inverseMonoidal
    (w.doubleTwistEquivalence w').IsMonoidal :=
  letI := doubleTwistMonoidal h
  letI := (w.doubleTwistEquivalence w').inverseMonoidal
  inferInstance

end TauCeti.AssociatorTwist
