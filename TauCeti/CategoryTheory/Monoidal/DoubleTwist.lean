/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.InvolutionTwist

/-!
# Twisting the associator twice

Let `w` be a twist of the associator of a monoidal category `C` (`TauCeti.AssociatorTwist`). The
inverse automorphisms of `w` are a twist of the associator of the twisted category
(`TauCeti.AssociatorTwist.inverse`), and twisting by both gives back the monoidal category `C`: the
two monoidal structures on the same category are equal
(`TauCeti.AssociatorTwist.inverse_instMonoidalCategory`), and the identity functor is a monoidal
equivalence with identity structure morphisms (`TauCeti.AssociatorTwist.doubleTwistEquivalence`,
`TauCeti.AssociatorTwist.doubleTwistMonoidal`).

A natural endomorphism `z` of the identity functor of `C` is also one of the identity functor of the
twisted category, and it is monoidal there if it is monoidal on `C`, since this condition does not
involve the associator. For a linear category in which `2` is invertible, let `z` be a monoidal
involution. The twist by `z` is then its own inverse: the twist by `z` of the twist by `z` is `C`
(`TauCeti.AssociatorTwist.ofInvolution_twistedEnd`).

## Main declarations

* `TauCeti.AssociatorTwist.twistedEnd`: an endomorphism of the identity functor, on the twisted
  category.
* `TauCeti.AssociatorTwist.inverse`: the inverse twist.
* `TauCeti.AssociatorTwist.inverse_instMonoidalCategory`: the inverse twist of the twist of `C` has
  the monoidal structure of `C`.
* `TauCeti.AssociatorTwist.doubleTwistEquivalence`: the monoidal equivalence.
* `TauCeti.AssociatorTwist.ofInvolution_twistedEnd`: the twist by an involution is its own inverse.
* `TauCeti.AssociatorTwist.ofInvolution_twistedEnd_instMonoidalCategory`: twisting twice by an
  involution gives back the monoidal structure of `C`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §2.3, for `Vec_G^ω`.
-/

public noncomputable section

open CategoryTheory MonoidalCategory

universe v u w

namespace TauCeti.AssociatorTwist

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (w : AssociatorTwist C)

/-! ### Endomorphisms of the identity functor -/

/-- A natural endomorphism of the identity functor of `C`, as one of the identity functor of the
twisted category, which has the same objects and morphisms. -/
def twistedEnd (z : 𝟭 C ⟶ 𝟭 C) : 𝟭 w.Twisted ⟶ 𝟭 w.Twisted where
  app X := w.toTwisted.map (z.app (w.ofTwisted.obj X))
  naturality _ _ f := z.naturality (w.ofTwisted.map f)

@[simp]
theorem twistedEnd_app (z : 𝟭 C ⟶ 𝟭 C) (X : w.Twisted) :
    (w.twistedEnd z).app X = w.toTwisted.map (z.app (w.ofTwisted.obj X)) := (rfl)

@[simp]
theorem twistedEnd_id : w.twistedEnd (𝟙 (𝟭 C)) = 𝟙 (𝟭 w.Twisted) := (rfl)

@[simp]
theorem twistedEnd_comp (z z' : 𝟭 C ⟶ 𝟭 C) :
    w.twistedEnd (z ≫ z') = w.twistedEnd z ≫ w.twistedEnd z' := (rfl)

/-- An involution of the identity functor of `C` is one of that of the twisted category. -/
theorem twistedEnd_comp_self {z : 𝟭 C ⟶ 𝟭 C} (hz : z ≫ z = 𝟙 _) :
    w.twistedEnd z ≫ w.twistedEnd z = 𝟙 _ := by
  rw [← twistedEnd_comp, hz, twistedEnd_id]

/-- A monoidal endomorphism of the identity functor of `C` is monoidal on the twisted category. -/
instance (z : 𝟭 C ⟶ 𝟭 C) [NatTrans.IsMonoidal z] : NatTrans.IsMonoidal (w.twistedEnd z) where
  -- The unit object, the tensor product and the unit and tensor comparisons of the identity functor
  -- are those of `C`.
  unit := by exact NatTrans.IsMonoidal.unit (τ := z)
  tensor X Y := by exact NatTrans.IsMonoidal.tensor (τ := z) (w.ofTwisted.obj X) (w.ofTwisted.obj Y)

/-! ### The inverse twist -/

private theorem inverse_naturality {X X' Y Y' Z Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (f ⊗ₘ g ⊗ₘ h) ≫ (w.app X' Y' Z').inv = (w.app X Y Z).inv ≫ (f ⊗ₘ g ⊗ₘ h) := by
  rw [Iso.comp_inv_eq, Category.assoc, w.naturality, Iso.inv_hom_id_assoc]

private theorem inverse_pentagon (W X Y Z : C) :
    (((α_ W X Y).hom ≫ (w.app W X Y).hom) ≫ (w.app W X Y).inv) ▷ Z ≫
        (((α_ W (X ⊗ Y) Z).hom ≫ (w.app W (X ⊗ Y) Z).hom) ≫ (w.app W (X ⊗ Y) Z).inv) ≫
          W ◁ (((α_ X Y Z).hom ≫ (w.app X Y Z).hom) ≫ (w.app X Y Z).inv) =
      (((α_ (W ⊗ X) Y Z).hom ≫ (w.app (W ⊗ X) Y Z).hom) ≫ (w.app (W ⊗ X) Y Z).inv) ≫
        ((α_ W X (Y ⊗ Z)).hom ≫ (w.app W X (Y ⊗ Z)).hom) ≫ (w.app W X (Y ⊗ Z)).inv := by
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, MonoidalCategory.pentagon]

private theorem inverse_app_unit (X Y : C) : (w.app X (𝟙_ C) Y).inv = 𝟙 _ := by
  rw [← cancel_epi (w.app X (𝟙_ C) Y).hom, Iso.hom_inv_id, w.app_unit, Category.comp_id]

/-- **The inverse twist**: the inverses of the automorphisms of a twist of the associator of `C` are
a twist of the associator of the twisted category. -/
def inverse : AssociatorTwist w.Twisted where
  app X Y Z := w.toTwisted.mapIso (w.app (w.ofTwisted.obj X) (w.ofTwisted.obj Y)
    (w.ofTwisted.obj Z)).symm
  -- The tensor product and the composition of the twisted category are those of `C`, and its
  -- associator is given by `associator_hom`.
  naturality f g h := by exact w.inverse_naturality f g h
  pentagon W X Y Z := by exact w.inverse_pentagon W X Y Z
  app_unit X Y := by exact w.inverse_app_unit X Y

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

omit [MonoidalCategory C] in
/-- Monoidal structures with the same data are equal, since the other fields are propositions. -/
private theorem monoidalCategory_eq {M M' : MonoidalCategory C}
    (h : M.toMonoidalCategoryStruct = M'.toMonoidalCategoryStruct) : M = M' := by
  cases M
  cases M'
  cases h
  rfl

/-- **Twisting by `w` and then by its inverse gives back `C`**: the monoidal structures are equal,
on the same category. -/
theorem inverse_instMonoidalCategory :
    (w.inverse.instMonoidalCategory : MonoidalCategory C) = ‹MonoidalCategory C› := by
  -- The two structures have the same tensor product and unitors, by definition.
  exact monoidalCategory_eq <| congrArg (fun a : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ≅ X ⊗ Y ⊗ Z ↦
      { ‹MonoidalCategory C›.toMonoidalCategoryStruct with associator := a })
      (funext fun X ↦ funext fun Y ↦ funext fun Z ↦ Iso.ext (w.inverse_associator_hom X Y Z))

/-! ### The monoidal equivalence -/

variable (w' : AssociatorTwist w.Twisted)

/-- The equivalence between `C` and a twist of the twisted category that is the identity on objects
and morphisms. It is exposed, as `equivalence` is, since the statements on its structure morphisms
identify its values with the objects of `C`. -/
@[expose, simps]
def doubleTwistEquivalence : C ≌ w'.Twisted where
  functor := w.toTwisted ⋙ w'.toTwisted
  inverse := w'.ofTwisted ⋙ w.ofTwisted
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := Category.comp_id (obj := C) _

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
      μIso_hom_natural_left := fun f Z ↦ by
        exact (Category.comp_id (f ▷ Z)).trans (Category.id_comp (f ▷ Z)).symm
      μIso_hom_natural_right := fun Z f ↦ by
        exact (Category.comp_id (Z ◁ f)).trans (Category.id_comp (Z ◁ f)).symm
      associativity := fun X Y Z ↦ by
        subst h
        exact w.double_associativity X Y Z
      left_unitality := fun X ↦ by
        have e : (λ_ X).hom = 𝟙 (𝟙_ C) ▷ X ≫ 𝟙 (𝟙_ C ⊗ X) ≫ (λ_ X).hom := by simp
        exact e
      right_unitality := fun X ↦ by
        have e : (ρ_ X).hom = X ◁ 𝟙 (𝟙_ C) ≫ 𝟙 (X ⊗ 𝟙_ C) ≫ (ρ_ X).hom := by simp
        exact e }

/-- The unit comparison of `doubleTwistMonoidal` is the identity. -/
theorem doubleTwistMonoidal_ε (h : w' = w.inverse) :
    letI := doubleTwistMonoidal h
    Functor.LaxMonoidal.ε (w.doubleTwistEquivalence w').functor = 𝟙 (𝟙_ C) := (rfl)

/-- The tensor comparison of `doubleTwistMonoidal` is the identity. -/
theorem doubleTwistMonoidal_μ (h : w' = w.inverse) (X Y : C) :
    letI := doubleTwistMonoidal h
    Functor.LaxMonoidal.μ (w.doubleTwistEquivalence w').functor X Y = 𝟙 (X ⊗ Y) := (rfl)

/-- The inverse unit comparison of `doubleTwistMonoidal` is the identity. -/
theorem doubleTwistMonoidal_η (h : w' = w.inverse) :
    letI := doubleTwistMonoidal h
    Functor.OplaxMonoidal.η (w.doubleTwistEquivalence w').functor = 𝟙 (𝟙_ C) := (rfl)

/-- The inverse tensor comparison of `doubleTwistMonoidal` is the identity. -/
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

/-! ### The twist by an involution -/

section Involution

variable [Preadditive C] (R : Type*) [CommRing R] [Linear R C] [Invertible (2 : R)]

/-- The odd part of an object for `z` is the same in the twisted category. -/
@[simp]
theorem oddPart_twistedEnd (z : 𝟭 C ⟶ 𝟭 C) (X : w.Twisted) :
    oddPart R (w.twistedEnd z) X = w.toTwisted.map (oddPart R z (w.ofTwisted.obj X)) :=
  -- The linear structure of the twisted category is that of `C`.
  (oddPart_def R (w.twistedEnd z) X).trans (oddPart_def R z (w.ofTwisted.obj X)).symm

variable [MonoidalPreadditive C] [MonoidalLinear R C] {z : 𝟭 C ⟶ 𝟭 C} [NatTrans.IsMonoidal z]

/-- **The twist by an involution is its own inverse**: on the twist of `C` by `z`, the twist by `z`
is the inverse twist. -/
theorem ofInvolution_twistedEnd (hz : z ≫ z = 𝟙 _) :
    ofInvolution R ((ofInvolution R z hz).twistedEnd z)
        ((ofInvolution R z hz).twistedEnd_comp_self hz) = (ofInvolution R z hz).inverse := by
  refine AssociatorTwist.ext fun X Y Z ↦ ?_
  rw [ofInvolution_app_hom, inverse_app_hom, ofInvolution_app_inv, oddPart_twistedEnd,
    oddPart_twistedEnd, oddPart_twistedEnd]
  -- The tensor product and the linear structure of the twisted category are those of `C`.
  rfl

/-- **Twisting twice by an involution gives back `C`**: the monoidal structures are equal, on the
same category. -/
theorem ofInvolution_twistedEnd_instMonoidalCategory (hz : z ≫ z = 𝟙 _) :
    ((ofInvolution R ((ofInvolution R z hz).twistedEnd z)
      ((ofInvolution R z hz).twistedEnd_comp_self hz)).instMonoidalCategory : MonoidalCategory C) =
        ‹MonoidalCategory C› := by
  rw [ofInvolution_twistedEnd]
  exact inverse_instMonoidalCategory _

end Involution

end TauCeti.AssociatorTwist
