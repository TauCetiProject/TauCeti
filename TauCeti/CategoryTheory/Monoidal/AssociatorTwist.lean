/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Twisting the associator of a monoidal category

Let `C` be a monoidal category. A `TauCeti.AssociatorTwist C` is a natural automorphism
`w X Y Z` of `X ⊗ (Y ⊗ Z)` for which the composites `(α_ X Y Z).hom ≫ w X Y Z` satisfy the pentagon
and triangle identities. These identities say that `w` is a normalized 3-cocycle on `C`, with values
in automorphisms. The **twisted monoidal category** `w.Twisted` is a type synonym of `C` with the
category structure, tensor product and unitors of `C`, and with associator
`(α_ X Y Z).hom ≫ w X Y Z`.

For an `R`-linear monoidal category graded by a monoid, a normalized 3-cocycle on the monoid with
values in the units of `R` gives such a `w`; this is the passage from `Vec_G` to `Vec_G^ω`. The
definition covers also the case in which only the morphisms, not the
objects, are homogeneous, such as the twist of the representations of a group by a 3-cocycle on the
characters of a central subgroup.

The twisted associator on the category of all `I`-graded objects of `C` is
`TauCeti.TwistedGradedObject`, which needs coproducts in `C` and a cocycle on `I` with values in
scalars. Here `C` is any monoidal category, and the twist is a family of automorphisms.

A natural endomorphism of the identity functor of `C` is also one of the identity functor of the
twisted category (`TauCeti.AssociatorTwist.twistedEnd`), and it is monoidal there if it is monoidal
on `C`, since this condition does not involve the associator.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, §2.3, for `Vec_G^ω`.
-/

public section

open CategoryTheory MonoidalCategory

universe v v' u u'

namespace TauCeti

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- A **twist of the associator** of a monoidal category: a natural automorphism of the triple
tensor product for which the associator followed by it satisfies the pentagon and triangle
identities. -/
structure AssociatorTwist where
  /-- The automorphism of `X ⊗ (Y ⊗ Z)` by which the associator is multiplied. -/
  app (X Y Z : C) : X ⊗ Y ⊗ Z ≅ X ⊗ Y ⊗ Z
  /-- The automorphism is natural in the three objects. -/
  naturality {X X' Y Y' Z Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (f ⊗ₘ g ⊗ₘ h) ≫ (app X' Y' Z').hom = (app X Y Z).hom ≫ (f ⊗ₘ g ⊗ₘ h)
  /-- The twisted associator satisfies the pentagon identity. -/
  pentagon (W X Y Z : C) :
    ((α_ W X Y).hom ≫ (app W X Y).hom) ▷ Z ≫ ((α_ W (X ⊗ Y) Z).hom ≫ (app W (X ⊗ Y) Z).hom) ≫
        W ◁ ((α_ X Y Z).hom ≫ (app X Y Z).hom) =
      ((α_ (W ⊗ X) Y Z).hom ≫ (app (W ⊗ X) Y Z).hom) ≫
        (α_ W X (Y ⊗ Z)).hom ≫ (app W X (Y ⊗ Z)).hom
  /-- The automorphism is trivial when the middle object is the unit. -/
  app_unit (X Y : C) : (app X (𝟙_ C) Y).hom = 𝟙 _

namespace AssociatorTwist

attribute [simp] app_unit

variable {C}

/-- Two twists of the associator are equal if their automorphisms have the same underlying
morphisms. -/
@[ext]
theorem ext {w w' : AssociatorTwist C} (h : ∀ X Y Z, (w.app X Y Z).hom = (w'.app X Y Z).hom) :
    w = w' := by
  have happ : w.app = w'.app := by
    funext X Y Z
    exact Iso.ext (h X Y Z)
  obtain ⟨a, _, _, _⟩ := w
  obtain ⟨b, _, _, _⟩ := w'
  obtain rfl : a = b := happ
  rfl

/-- The inverses of the automorphisms are natural in the three objects. -/
theorem inv_naturality (w : AssociatorTwist C) {X X' Y Y' Z Z' : C} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : Z ⟶ Z') :
    (f ⊗ₘ g ⊗ₘ h) ≫ (w.app X' Y' Z').inv = (w.app X Y Z).inv ≫ (f ⊗ₘ g ⊗ₘ h) :=
  (CommSq.vert_inv (CommSq.mk (w.naturality f g h))).w

/-- The inverse of the automorphism is trivial when the middle object is the unit. -/
@[simp]
theorem app_unit_inv (w : AssociatorTwist C) (X Y : C) : (w.app X (𝟙_ C) Y).inv = 𝟙 _ :=
  (Iso.inv_eq_inv _ (Iso.refl _)).mpr (w.app_unit X Y)

/-- The monoidal category with the associator of `C` multiplied by `w`: a type synonym of `C`. -/
@[expose]
def Twisted (_w : AssociatorTwist C) : Type u := C

variable (w : AssociatorTwist C)

private theorem associator_naturality' {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (f₃ : X₃ ⟶ Y₃) : ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (α_ _ _ _).hom ≫ (w.app _ _ _).hom =
      ((α_ _ _ _).hom ≫ (w.app _ _ _).hom) ≫ (f₁ ⊗ₘ f₂ ⊗ₘ f₃) := by
  rw [MonoidalCategory.associator_naturality_assoc, Category.assoc, w.naturality]

private theorem triangle' (X Y : C) :
    ((α_ X (𝟙_ C) Y).hom ≫ (w.app _ _ _).hom) ≫ X ◁ (λ_ Y).hom = (ρ_ X).hom ▷ Y := by
  rw [w.app_unit, Category.comp_id, MonoidalCategory.triangle]

instance : Category.{v} w.Twisted := inferInstanceAs (Category C)

/-- The twisted monoidal structure: the tensor product and the unitors of `C`, and the associator
of `C` followed by the twist. -/
@[simps! tensorObj tensorUnit whiskerLeft whiskerRight tensorHom leftUnitor rightUnitor]
instance instMonoidalCategory : MonoidalCategory w.Twisted where
  tensorObj X Y := (X ⊗ Y : C)
  whiskerLeft X _ _ f := MonoidalCategoryStruct.whiskerLeft (C := C) X f
  whiskerRight f Y := MonoidalCategoryStruct.whiskerRight (C := C) f Y
  tensorHom f g := MonoidalCategoryStruct.tensorHom (C := C) f g
  tensorUnit := 𝟙_ C
  associator X Y Z := MonoidalCategoryStruct.associator (C := C) X Y Z ≪≫ w.app X Y Z
  leftUnitor X := MonoidalCategoryStruct.leftUnitor (C := C) X
  rightUnitor X := MonoidalCategoryStruct.rightUnitor (C := C) X
  tensorHom_def f g := MonoidalCategory.tensorHom_def (C := C) f g
  id_tensorHom_id X Y := MonoidalCategory.id_tensorHom_id (C := C) X Y
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    MonoidalCategory.tensorHom_comp_tensorHom (C := C) f₁ f₂ g₁ g₂
  whiskerLeft_id X Y := MonoidalCategory.whiskerLeft_id (C := C) X Y
  id_whiskerRight X Y := MonoidalCategory.id_whiskerRight (C := C) X Y
  associator_naturality f₁ f₂ f₃ := by exact w.associator_naturality' f₁ f₂ f₃
  leftUnitor_naturality f := MonoidalCategory.leftUnitor_naturality (C := C) f
  rightUnitor_naturality f := MonoidalCategory.rightUnitor_naturality (C := C) f
  pentagon W X Y Z := w.pentagon W X Y Z
  triangle X Y := by exact w.triangle' X Y

@[simp]
theorem associator_hom (X Y Z : w.Twisted) :
    (α_ X Y Z).hom = (MonoidalCategoryStruct.associator (C := C) X Y Z).hom ≫ (w.app X Y Z).hom :=
  (rfl)

@[simp]
theorem associator_inv (X Y Z : w.Twisted) :
    (α_ X Y Z).inv = (w.app X Y Z).inv ≫ (MonoidalCategoryStruct.associator (C := C) X Y Z).inv :=
  (rfl)

/-- The identity functor from `C` to the twisted category. It is an equivalence of categories; it is
monoidal with identity structure morphisms only when the twist is trivial. -/
@[expose, simps!]
def toTwisted : C ⥤ w.Twisted := 𝟭 C

/-- The identity functor from the twisted category to `C`. -/
@[expose, simps!]
def ofTwisted : w.Twisted ⥤ C := 𝟭 C

/-- The twisted category is equivalent, as a category, to `C`. -/
@[expose, simps]
def equivalence : C ≌ w.Twisted where
  functor := w.toTwisted
  inverse := w.ofTwisted
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := Category.comp_id (obj := C) _

instance : w.toTwisted.IsEquivalence := w.equivalence.isEquivalence_functor

instance : w.ofTwisted.IsEquivalence := w.equivalence.isEquivalence_inverse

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

section Linear

variable [Preadditive C]

instance : Preadditive w.Twisted := inferInstanceAs (Preadditive C)

instance [MonoidalPreadditive C] : MonoidalPreadditive w.Twisted where
  whiskerLeft_zero := MonoidalPreadditive.whiskerLeft_zero (C := C)
  zero_whiskerRight := MonoidalPreadditive.zero_whiskerRight (C := C)
  whiskerLeft_add := MonoidalPreadditive.whiskerLeft_add (C := C)
  add_whiskerRight := MonoidalPreadditive.add_whiskerRight (C := C)

instance : w.toTwisted.Additive where

instance : w.ofTwisted.Additive where

variable (R : Type*) [Semiring R] [Linear R C]

instance : Linear R w.Twisted := inferInstanceAs (Linear R C)

instance [MonoidalPreadditive C] [MonoidalLinear R C] : MonoidalLinear R w.Twisted where
  whiskerLeft_smul := MonoidalLinear.whiskerLeft_smul (C := C)
  smul_whiskerRight := MonoidalLinear.smul_whiskerRight (C := C)

instance : w.toTwisted.Linear R where

instance : w.ofTwisted.Linear R where

end Linear

/-! ### Monoidal functors between twisted categories -/

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] {w} {w' : AssociatorTwist D}

variable (w w') in
/-- A functor `C ⥤ D` as a functor between twisted categories. -/
@[expose, simps!]
def mapTwisted (F : C ⥤ D) : w.Twisted ⥤ w'.Twisted := w.ofTwisted ⋙ F ⋙ w'.toTwisted

instance (F : C ⥤ D) [F.Faithful] : (mapTwisted w w' F).Faithful where
  map_injective h := F.map_injective h

instance (F : C ⥤ D) [F.Full] : (mapTwisted w w' F).Full where
  map_surjective f := F.map_surjective f

section MapLinear

variable [Preadditive C] [Preadditive D] (F : C ⥤ D)

instance [F.Additive] : (mapTwisted w w' F).Additive where
  map_add := F.map_add

instance (R : Type*) [Semiring R] [Linear R C] [Linear R D] [F.Linear R] :
    (mapTwisted w w' F).Linear R where
  map_smul f r := F.map_smul r f

end MapLinear

open Functor.LaxMonoidal in
private theorem map_associativity (F : C ⥤ D) [F.LaxMonoidal]
    (h : ∀ X Y Z : C, (w'.app (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ F.obj X ◁ μ F Y Z ≫
        μ F X (Y ⊗ Z) = F.obj X ◁ μ F Y Z ≫ μ F X (Y ⊗ Z) ≫ F.map (w.app X Y Z).hom)
    (X Y Z : C) :
    μ F X Y ▷ F.obj Z ≫ μ F (X ⊗ Y) Z ≫ F.map ((α_ X Y Z).hom ≫ (w.app X Y Z).hom) =
      ((α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ (w'.app _ _ _).hom) ≫
        F.obj X ◁ μ F Y Z ≫ μ F X (Y ⊗ Z) := by
  rw [Functor.map_comp, associativity_assoc, Category.assoc, h]

end AssociatorTwist

end TauCeti

namespace CategoryTheory.Functor

open TauCeti AssociatorTwist

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D] {w : AssociatorTwist C} {w' : AssociatorTwist D}

variable (F : C ⥤ D) [F.Monoidal]
  (h : ∀ X Y Z : C, (w'.app (F.obj X) (F.obj Y) (F.obj Z)).hom ≫
      F.obj X ◁ Functor.LaxMonoidal.μ F Y Z ≫ Functor.LaxMonoidal.μ F X (Y ⊗ Z) =
    F.obj X ◁ Functor.LaxMonoidal.μ F Y Z ≫ Functor.LaxMonoidal.μ F X (Y ⊗ Z) ≫
      F.map (w.app X Y Z).hom)

/-- **A monoidal functor that is compatible with the twists is monoidal between the twisted
categories**, with the same structure morphisms. -/
@[implicit_reducible]
def monoidalMapTwisted : (mapTwisted w w' F).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := w'.toTwisted.mapIso (Functor.Monoidal.εIso F)
      μIso := fun X Y => w'.toTwisted.mapIso (Functor.Monoidal.μIso F (X : C) (Y : C))
      μIso_hom_natural_left := fun f Z => by
        exact Functor.LaxMonoidal.μ_natural_left F (C := C) f Z
      μIso_hom_natural_right := fun Z f => by
        exact Functor.LaxMonoidal.μ_natural_right F (C := C) Z f
      associativity := fun X Y Z => by exact map_associativity F h X Y Z
      left_unitality := fun X => by exact Functor.LaxMonoidal.left_unitality F (C := C) X
      right_unitality := fun X => by exact Functor.LaxMonoidal.right_unitality F (C := C) X }

/-- The unit comparison of the functor between the twists is that of `F`. -/
theorem monoidalMapTwisted_ε :
    letI := monoidalMapTwisted F h
    Functor.LaxMonoidal.ε (mapTwisted w w' F) = Functor.LaxMonoidal.ε F := (rfl)

/-- The tensor comparison of the functor between the twists is that of `F`. -/
theorem monoidalMapTwisted_μ (X Y : C) :
    letI := monoidalMapTwisted F h
    Functor.LaxMonoidal.μ (mapTwisted w w' F) X Y = Functor.LaxMonoidal.μ F X Y := (rfl)

/-- The inverse unit comparison of the functor between the twists is that of `F`. -/
theorem monoidalMapTwisted_η :
    letI := monoidalMapTwisted F h
    Functor.OplaxMonoidal.η (mapTwisted w w' F) = Functor.OplaxMonoidal.η F := (rfl)

/-- The inverse tensor comparison of the functor between the twists is that of `F`. -/
theorem monoidalMapTwisted_δ (X Y : C) :
    letI := monoidalMapTwisted F h
    Functor.OplaxMonoidal.δ (mapTwisted w w' F) X Y = Functor.OplaxMonoidal.δ F X Y := (rfl)

end CategoryTheory.Functor
