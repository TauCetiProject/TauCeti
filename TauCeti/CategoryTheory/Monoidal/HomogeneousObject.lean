/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Transport
public import TauCeti.CategoryTheory.Linear.Endomorphism

/-!
# Objects of a category placed in a degree

Let `C` be a category with zero morphisms and `G` a type. A **homogeneous object** is a pair
`(X, g)` of an object of `C` and a degree `g : G`; a morphism `(X, g) ⟶ (Y, h)` is a morphism
`X ⟶ Y` of `C` which is zero when `g ≠ h`. The category `TauCeti.HomogeneousObject C G` of these
pairs has zero morphisms. It is preadditive or `R`-linear when `C` is. If `C` is monoidal
preadditive and `G` is an additive monoid, then `(X, g) ⊗ (Y, h) = (X ⊗ Y, g + h)` makes it a
monoidal category.

A functor that preserves zero morphisms acts on homogeneous objects and keeps the degrees
(`TauCeti.HomogeneousObject.mapFunctor`).

When `C` has a zero object, this category is equivalent to the full subcategory of the `G`-graded
objects of `C` on the objects concentrated in one degree. The definition here needs neither zero
objects nor coproducts in `C`. The equivalence is not proved in this file.
-/

public section

open CategoryTheory MonoidalCategory

universe v v' v'' u u' u'' w

namespace TauCeti

/-- An object of `C` placed in a degree of `G`. -/
@[ext]
structure HomogeneousObject (C : Type u) (G : Type w) where
  /-- The underlying object. -/
  obj : C
  /-- The degree. -/
  deg : G

namespace HomogeneousObject

variable {C : Type u} [Category.{v} C] {G : Type w}

section HasZeroMorphisms

variable [Limits.HasZeroMorphisms C]

/-- A morphism of homogeneous objects: a morphism of the underlying objects which vanishes unless
the degrees agree. -/
@[ext]
structure Hom (X Y : HomogeneousObject C G) : Type v where
  /-- The underlying morphism. -/
  hom : X.obj ⟶ Y.obj
  /-- A morphism between objects of different degrees is zero. -/
  hom_eq_zero : X.deg ≠ Y.deg → hom = 0

@[simps id_hom comp_hom]
instance : Category (HomogeneousObject C G) where
  Hom := Hom
  id X := ⟨𝟙 X.obj, fun h => absurd rfl h⟩
  comp {X Y Z} f g := ⟨f.hom ≫ g.hom, fun h => by
    by_cases h' : X.deg = Y.deg
    · rw [g.hom_eq_zero (h' ▸ h), Limits.comp_zero]
    · rw [f.hom_eq_zero h', Limits.zero_comp]⟩

@[ext]
theorem hom_ext {X Y : HomogeneousObject C G} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- A morphism of `C` between objects placed in the same degree. -/
@[expose, simps]
def homMk {X Y : HomogeneousObject C G} (f : X.obj ⟶ Y.obj) (h : X.deg = Y.deg) : X ⟶ Y where
  hom := f
  hom_eq_zero h' := absurd h h'

/-- An isomorphism of `C` between objects placed in the same degree. -/
@[expose, simps]
def isoMk {X Y : HomogeneousObject C G} (e : X.obj ≅ Y.obj) (h : X.deg = Y.deg) : X ≅ Y where
  hom := homMk e.hom h
  inv := homMk e.inv h.symm

/-- Morphisms between objects of different degrees are zero. -/
theorem subsingleton_hom_of_deg_ne {X Y : HomogeneousObject C G} (h : X.deg ≠ Y.deg) :
    Subsingleton (X ⟶ Y) :=
  ⟨fun f g => hom_ext ((f.hom_eq_zero h).trans (g.hom_eq_zero h).symm)⟩

instance {X Y : HomogeneousObject C G} : Zero (X ⟶ Y) := ⟨⟨0, fun _ => rfl⟩⟩

@[simp]
theorem zero_hom {X Y : HomogeneousObject C G} : (0 : X ⟶ Y).hom = 0 := (rfl)

instance : Limits.HasZeroMorphisms (HomogeneousObject C G) where
  comp_zero _ _ := hom_ext Limits.comp_zero
  zero_comp _ _ _ _ := hom_ext Limits.zero_comp

variable (C G) in
/-- The functor forgetting the degree. It is faithful. -/
@[expose, implicit_reducible, simps]
def forget : HomogeneousObject C G ⥤ C where
  obj X := X.obj
  map f := f.hom

instance : (forget C G).Faithful where
  map_injective h := hom_ext h

instance : (forget C G).PreservesZeroMorphisms where

section MapFunctor

variable {D : Type u'} [Category.{v'} D] [Limits.HasZeroMorphisms D]

variable (G) in
/-- The functor on homogeneous objects given by a functor `F` that preserves zero morphisms: it
applies `F` and keeps the degrees. -/
@[expose, simps]
def mapFunctor (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    HomogeneousObject C G ⥤ HomogeneousObject D G where
  obj X := ⟨F.obj X.obj, X.deg⟩
  map f := ⟨F.map f.hom, fun h => by rw [f.hom_eq_zero h, F.map_zero]⟩
  map_id X := hom_ext (F.map_id X.obj)
  map_comp f g := hom_ext (F.map_comp f.hom g.hom)

variable (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- Applying a functor to homogeneous objects and forgetting the degree agree in either order. -/
theorem mapFunctor_comp_forget : mapFunctor G F ⋙ forget D G = forget C G ⋙ F := (rfl)

variable (C G) in
@[simp]
theorem mapFunctor_id : mapFunctor G (𝟭 C) = 𝟭 (HomogeneousObject C G) := (rfl)

theorem mapFunctor_comp {E : Type u''} [Category.{v''} E] [Limits.HasZeroMorphisms E] (F' : D ⥤ E)
    [F'.PreservesZeroMorphisms] : mapFunctor G (F ⋙ F') = mapFunctor G F ⋙ mapFunctor G F' := (rfl)

instance : (mapFunctor G F).PreservesZeroMorphisms where
  map_zero _ _ := hom_ext (F.map_zero _ _)

instance [F.Faithful] : (mapFunctor G F).Faithful where
  map_injective h := hom_ext (F.map_injective (congrArg Hom.hom h))

instance [F.Full] : (mapFunctor G F).Full where
  map_surjective {X Y} g := by
    by_cases h : X.deg = Y.deg
    · exact ⟨homMk (F.preimage g.hom) h, hom_ext (F.map_preimage g.hom)⟩
    · exact ⟨0, (subsingleton_hom_of_deg_ne (X := (mapFunctor G F).obj X)
        (Y := (mapFunctor G F).obj Y) h).elim _ _⟩

end MapFunctor

end HasZeroMorphisms

/-! ### The linear structure -/

section Preadditive

variable [Preadditive C] {X Y : HomogeneousObject C G}

instance : Add (X ⟶ Y) :=
  ⟨fun f g => ⟨f.hom + g.hom, fun h => by rw [f.hom_eq_zero h, g.hom_eq_zero h, add_zero]⟩⟩

instance : Neg (X ⟶ Y) := ⟨fun f => ⟨-f.hom, fun h => by rw [f.hom_eq_zero h, neg_zero]⟩⟩

instance : Sub (X ⟶ Y) :=
  ⟨fun f g => ⟨f.hom - g.hom, fun h => by rw [f.hom_eq_zero h, g.hom_eq_zero h, sub_zero]⟩⟩

instance {S : Type*} [SMulZeroClass S (X.obj ⟶ Y.obj)] : SMul S (X ⟶ Y) :=
  ⟨fun r f => ⟨r • f.hom, fun h => by rw [f.hom_eq_zero h, smul_zero]⟩⟩

@[simp]
theorem add_hom (f g : X ⟶ Y) : (f + g).hom = f.hom + g.hom := (rfl)

@[simp]
theorem neg_hom (f : X ⟶ Y) : (-f).hom = -f.hom := (rfl)

@[simp]
theorem sub_hom (f g : X ⟶ Y) : (f - g).hom = f.hom - g.hom := (rfl)

@[simp]
theorem smul_hom {S : Type*} [SMulZeroClass S (X.obj ⟶ Y.obj)] (r : S) (f : X ⟶ Y) :
    (r • f).hom = r • f.hom := (rfl)

instance : AddCommGroup (X ⟶ Y) := fast_instance%
  Function.Injective.addCommGroup (fun f : X ⟶ Y => f.hom) (fun _ _ h => hom_ext h) rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Preadditive (HomogeneousObject C G) where
  add_comp _ _ _ _ _ _ := hom_ext (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := hom_ext (Preadditive.comp_add _ _ _ _ _ _)

instance : (forget C G).Additive where

variable (R : Type*) [Semiring R] [Linear R C]

instance : Module R (X ⟶ Y) := fast_instance%
  Function.Injective.module R ((forget C G).mapAddHom (X := X) (Y := Y)) (fun _ _ h => hom_ext h)
    fun _ _ => rfl

instance : Linear R (HomogeneousObject C G) where
  smul_comp _ _ _ _ _ _ := hom_ext (Linear.smul_comp _ _ _ _ _ _)
  comp_smul _ _ _ _ _ _ := hom_ext (Linear.comp_smul _ _ _ _ _ _)

instance : (forget C G).Linear R where

section MapFunctor

variable {D : Type u'} [Category.{v'} D] [Preadditive D] (F : C ⥤ D)

instance [F.Additive] : (mapFunctor G F).Additive where
  map_add := hom_ext F.map_add

instance [Linear R D] [F.PreservesZeroMorphisms] [F.Linear R] : (mapFunctor G F).Linear R where
  map_smul f r := hom_ext (F.map_smul r f.hom)

end MapFunctor

/-- The morphisms between objects of the same degree are those of the underlying objects. The
definition is exposed so that the map is `(forget C G).map` by definition. -/
@[expose]
def homLinearEquiv (h : X.deg = Y.deg) : (X ⟶ Y) ≃ₗ[R] (X.obj ⟶ Y.obj) where
  toFun f := f.hom
  invFun f := homMk f h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem homLinearEquiv_apply (h : X.deg = Y.deg) (f : X ⟶ Y) :
    homLinearEquiv R h f = f.hom := (rfl)

@[simp]
theorem homLinearEquiv_symm_apply (h : X.deg = Y.deg) (f : X.obj ⟶ Y.obj) :
    (homLinearEquiv R h).symm f = homMk f h := (rfl)

/-- The endomorphisms of a homogeneous object are those of the underlying object. -/
noncomputable def endAlgEquiv (S : Type*) [CommSemiring S] [Linear S C]
    (X : HomogeneousObject C G) : End X ≃ₐ[S] End X.obj :=
  AlgEquiv.ofBijective ((forget C G).mapEndAlgHom S X) <|
    ((forget C G).mapEndAlgHom_bijective_iff S X).mpr (homLinearEquiv S rfl).bijective

@[simp]
theorem endAlgEquiv_apply (S : Type*) [CommSemiring S] [Linear S C] (X : HomogeneousObject C G)
    (f : End X) : endAlgEquiv S X f = End.of f.asHom.hom :=
  End.ext ((forget C G).mapEndAlgHom_asHom S X f)

@[simp]
theorem endAlgEquiv_symm_apply (S : Type*) [CommSemiring S] [Linear S C]
    (X : HomogeneousObject C G) (g : End X.obj) :
    (endAlgEquiv S X).symm g = End.of (homMk g.asHom rfl) :=
  (endAlgEquiv S X).symm_apply_eq.mpr (endAlgEquiv_apply S X (End.of (homMk g.asHom rfl))).symm

end Preadditive

/-! ### The monoidal structure -/

section Monoidal

variable [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]

/-- The tensor product of morphisms: if the sums of the degrees differ, then the degrees of one of
the two factors differ. -/
private theorem tensorHom_eq_zero [Add G] {X Y X' Y' : HomogeneousObject C G} (f : X ⟶ Y)
    (g : X' ⟶ Y') (h : X.deg + X'.deg ≠ Y.deg + Y'.deg) : f.hom ⊗ₘ g.hom = 0 := by
  by_cases h₁ : X.deg = Y.deg
  · rw [g.hom_eq_zero fun h₂ => h (by rw [h₁, h₂]), MonoidalPreadditive.tensor_zero]
  · rw [f.hom_eq_zero h₁, MonoidalPreadditive.zero_tensor]

variable [AddMonoid G]

@[simps]
instance : MonoidalCategoryStruct (HomogeneousObject C G) where
  tensorObj X Y := ⟨X.obj ⊗ Y.obj, X.deg + Y.deg⟩
  whiskerLeft X _ _ f := ⟨X.obj ◁ f.hom, fun h => by
    simpa using tensorHom_eq_zero (𝟙 X) f h⟩
  whiskerRight f Y := ⟨f.hom ▷ Y.obj, fun h => by
    simpa using tensorHom_eq_zero f (𝟙 Y) h⟩
  tensorHom f g := ⟨f.hom ⊗ₘ g.hom, by exact tensorHom_eq_zero f g⟩
  tensorUnit := ⟨𝟙_ C, 0⟩
  associator X Y Z := isoMk (α_ X.obj Y.obj Z.obj) (add_assoc _ _ _)
  leftUnitor X := isoMk (λ_ X.obj) (zero_add _)
  rightUnitor X := isoMk (ρ_ X.obj) (add_zero _)

/-- The functor forgetting the degree commutes with tensor products. The definition is exposed so
that the structure morphisms of the monoidal functor are identities by definition. -/
@[expose]
def forgetInducingFunctorData : Monoidal.InducingFunctorData (forget C G) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _

/-- **Homogeneous objects form a monoidal category**, in which degrees add. -/
instance : MonoidalCategory (HomogeneousObject C G) :=
  Monoidal.induced (forget C G) forgetInducingFunctorData

/-- The functor forgetting the degree is monoidal, with identity structure morphisms. -/
instance : (forget C G).Monoidal :=
  Monoidal.fromInducedMonoidal (forget C G) forgetInducingFunctorData

@[simp]
theorem forget_ε : Functor.LaxMonoidal.ε (forget C G) = 𝟙 (𝟙_ C) := (rfl)

@[simp]
theorem forget_μ (X Y : HomogeneousObject C G) :
    Functor.LaxMonoidal.μ (forget C G) X Y = 𝟙 (X.obj ⊗ Y.obj) := (rfl)

@[simp]
theorem forget_η : Functor.OplaxMonoidal.η (forget C G) = 𝟙 (𝟙_ C) := (rfl)

@[simp]
theorem forget_δ (X Y : HomogeneousObject C G) :
    Functor.OplaxMonoidal.δ (forget C G) X Y = 𝟙 (X.obj ⊗ Y.obj) := (rfl)

instance : MonoidalPreadditive (HomogeneousObject C G) :=
  monoidalPreadditive_of_faithful (forget C G)

instance (R : Type*) [Semiring R] [Linear R C] [MonoidalLinear R C] :
    MonoidalLinear R (HomogeneousObject C G) :=
  .ofFaithful R (forget C G)

end Monoidal

end HomogeneousObject

end TauCeti
