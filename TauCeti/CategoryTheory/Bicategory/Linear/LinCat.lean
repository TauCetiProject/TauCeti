/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import TauCeti.CategoryTheory.Bicategory.Linear.Basic

/-!
# The strict linear 2-category of linear categories

For a semiring `R`, `TauCeti.LinCat R` is the strict `2`-category whose objects are the
`R`-linear categories, whose `1`-morphisms are the `R`-linear functors and whose `2`-morphisms
are all natural transformations between them. Its hom-categories are full subcategories of the
functor categories, with the preadditive and `R`-linear structures of Mathlib's
`CategoryTheory.functorCategoryPreadditive` and `CategoryTheory.functorCategoryLinear`, and
whiskering is additive and `R`-linear: whiskering `η` on the right by `H` has components
`H.map (η.app X)`, which is where linearity of the `1`-morphisms is used. So `LinCat R` is a
locally `R`-linear strict bicategory. It is the target of the linear `2`-representations of
linear `2`-categories, such as those of Kac–Moody `2`-categories.

The forgetful strict pseudofunctor `TauCeti.LinCat.forget` to Mathlib's `CategoryTheory.Cat`
forgets the linear structures. It is injective on the `1`-morphisms between any two objects and
fully faithful on hom-categories, so `LinCat R` is locally full over `Cat`, with the same
identities, composition, whiskering and coherence isomorphisms. It is not injective on objects,
because an underlying category may carry several preadditive and `R`-linear structures.

The bicategory structure follows that of Mathlib's `CategoryTheory.Cat.bicategory`. Tau Ceti's
`TauCeti.BicategoryInductionData` describes locally full sub-bicategories, but its
hom-categories are those of the ambient bicategory, and the hom-categories of `Cat` carry no
preadditive structure; here they are induced from the functor categories instead.

## Main definitions

* `TauCeti.LinCat R`: the type of `R`-linear categories.
* `TauCeti.LinCat.Hom`: `R`-linear functors, the `1`-morphisms of `LinCat R`.
* `TauCeti.LinCat.bicategory`: the bicategory structure, with natural transformations as
  `2`-morphisms.
* `TauCeti.LinCat.forget`: the forgetful strict pseudofunctor to `Cat`.

## Main results

* `TauCeti.LinCat.strict`: `LinCat R` is a strict bicategory.
* `TauCeti.LinCat.locallyPreadditive`, `TauCeti.LinCat.locallyLinear`: it is locally
  `R`-linear.
* `TauCeti.LinCat.forget_map_injective`, and the instances that the hom-functors of `forget` are
  full and faithful: `forget` is injective on the `1`-morphisms between any two objects and
  locally fully faithful.

## References

* Raphaël Rouquier, *2-Kac–Moody algebras*, arXiv:0812.5023, §2.1 and §5.1: linear `2`-categories
  and their `2`-representations in linear categories.
-/

@[expose] public section

universe w v u

namespace TauCeti

open CategoryTheory Bicategory

/-- An `R`-linear category: a category with a preadditive and an `R`-linear structure on its
morphisms. These are the objects of the strict linear `2`-category `LinCat R`. -/
structure LinCat (R : Type w) [Semiring R] : Type max w (u + 1) (v + 1) where
  /-- Construct a bundled `R`-linear category from the underlying type and its structures. -/
  of ::
  /-- The underlying type of objects. -/
  carrier : Type u
  /-- The category structure. -/
  [str : Category.{v} carrier]
  /-- The preadditive structure. -/
  [preadditive : Preadditive carrier]
  /-- The `R`-linear structure. -/
  [linear : Linear R carrier]

namespace LinCat

variable {R : Type w} [Semiring R]

instance : CoeSort (LinCat.{w, v, u} R) (Type u) :=
  ⟨LinCat.carrier⟩

attribute [instance] str preadditive linear

@[simp]
theorem coe_of (C : Type u) [Category.{v} C] [Preadditive C] [Linear R C] :
    (of C : LinCat.{w, v, u} R) = C :=
  rfl

/-- The `1`-morphisms of `LinCat R`: `R`-linear functors. -/
@[ext]
structure Hom (C D : LinCat.{w, v, u} R) where
  /-- The `1`-morphism of `LinCat R` given by an `R`-linear functor. -/
  ofFunctor ::
  /-- The underlying functor. -/
  toFunctor : C ⥤ D
  /-- The underlying functor is additive. -/
  [additive : toFunctor.Additive]
  /-- The underlying functor is `R`-linear. -/
  [linear : toFunctor.Linear R]

attribute [instance] Hom.additive Hom.linear

instance : Quiver (LinCat.{w, v, u} R) where
  Hom := Hom

/-- Two `1`-morphisms of `LinCat R` are equal when their underlying functors are. -/
@[ext]
theorem hom_ext {C D : LinCat.{w, v, u} R} {F G : C ⟶ D} (h : F.toFunctor = G.toFunctor) :
    F = G :=
  Hom.ext h

/-- The hom-category of `LinCat R` between `C` and `D` is the full subcategory of the functor
category `C ⥤ D` on the `R`-linear functors: a `2`-morphism `η : F ⟶ G` is a natural
transformation `η.hom : F.toFunctor ⟶ G.toFunctor`. -/
instance homCategory (C D : LinCat.{w, v, u} R) : Category.{max u v} (C ⟶ D) :=
  inferInstanceAs (Category (InducedCategory (C ⥤ D) Hom.toFunctor))

/-- The hom-categories of `LinCat R` are preadditive, as full subcategories of the functor
categories. -/
instance homPreadditive (C D : LinCat.{w, v, u} R) : Preadditive (C ⟶ D) :=
  inferInstanceAs (Preadditive (InducedCategory (C ⥤ D) Hom.toFunctor))

/-- The hom-categories of `LinCat R` are `R`-linear, as full subcategories of the functor
categories. -/
instance homLinear (C D : LinCat.{w, v, u} R) : Linear R (C ⟶ D) :=
  inferInstanceAs (Linear R (InducedCategory (C ⥤ D) Hom.toFunctor))

/-- The inclusion of linear functors and their natural transformations into the functor
category. The hom-category and its addition are induced along this projection. -/
def homToFunctor (C D : LinCat.{w, v, u} R) : (C ⟶ D) ⥤ (C ⥤ D) :=
  inducedFunctor Hom.toFunctor

instance (C D : LinCat.{w, v, u} R) : (homToFunctor C D).Additive :=
  Functor.inducedFunctor_additive Hom.toFunctor

instance (C D : LinCat.{w, v, u} R) : (homToFunctor C D).Full :=
  InducedCategory.full Hom.toFunctor

instance (C D : LinCat.{w, v, u} R) : (homToFunctor C D).Faithful :=
  InducedCategory.faithful Hom.toFunctor

instance (C D : LinCat.{w, v, u} R) : (homToFunctor C D).Linear R :=
  Functor.inducedFunctorLinear R Hom.toFunctor

section Hom₂

variable {C D : LinCat.{w, v, u} R} {F G H : C ⟶ D}

@[simp]
theorem homToFunctor_obj (F : C ⟶ D) : (homToFunctor C D).obj F = F.toFunctor :=
  rfl

@[simp]
theorem homToFunctor_map (η : F ⟶ G) : (homToFunctor C D).map η = η.hom :=
  rfl

/-- The `2`-morphism of `LinCat R` given by a natural transformation. -/
abbrev homMk (η : F.toFunctor ⟶ G.toFunctor) : F ⟶ G :=
  InducedCategory.homMk η

/-- The invertible `2`-morphism of `LinCat R` given by a natural isomorphism. -/
abbrev isoMk (e : F.toFunctor ≅ G.toFunctor) : F ≅ G :=
  InducedCategory.isoMk e

/-- Two `2`-morphisms of `LinCat R` are equal when their natural transformations are. -/
@[ext]
theorem hom₂_ext {η θ : F ⟶ G} (h : η.hom = θ.hom) : η = θ :=
  InducedCategory.hom_ext h

@[simp]
theorem homMk_hom (η : F.toFunctor ⟶ G.toFunctor) : (homMk η).hom = η :=
  rfl

@[simp]
theorem id_hom (F : C ⟶ D) : (𝟙 F : F ⟶ F).hom = 𝟙 F.toFunctor :=
  rfl

@[simp]
theorem comp_hom (η : F ⟶ G) (θ : G ⟶ H) : (η ≫ θ).hom = η.hom ≫ θ.hom :=
  rfl

@[simp]
theorem zero_hom : (0 : F ⟶ G).hom = 0 :=
  rfl

@[simp]
theorem add_hom (η θ : F ⟶ G) : (η + θ).hom = η.hom + θ.hom :=
  rfl

@[simp]
theorem neg_hom (η : F ⟶ G) : (-η).hom = -η.hom :=
  rfl

@[simp]
theorem sub_hom (η θ : F ⟶ G) : (η - θ).hom = η.hom - θ.hom :=
  rfl

@[simp]
theorem sum_hom {ι : Type*} (s : Finset ι) (η : ι → (F ⟶ G)) :
    (∑ i ∈ s, η i).hom = ∑ i ∈ s, (η i).hom :=
  map_sum InducedCategory.homAddEquiv η s

@[simp]
theorem smul_hom (r : R) (η : F ⟶ G) : (r • η).hom = r • η.hom :=
  rfl

end Hom₂

/-- The bicategory structure on `R`-linear categories, `R`-linear functors and natural
transformations. Identities, composition, whiskering and the coherence isomorphisms are those of
functors, as in `CategoryTheory.Cat.bicategory`. -/
instance bicategory : Bicategory.{max u v, max u v} (LinCat.{w, v, u} R) where
  id C := ⟨𝟭 C⟩
  comp F G := ⟨F.toFunctor ⋙ G.toFunctor⟩
  homCategory := homCategory
  whiskerLeft F _ _ η := homMk (Functor.whiskerLeft F.toFunctor η.hom)
  whiskerRight η H := homMk (Functor.whiskerRight η.hom H.toFunctor)
  associator F G H := isoMk (Functor.associator F.toFunctor G.toFunctor H.toFunctor)
  leftUnitor F := isoMk F.toFunctor.leftUnitor
  rightUnitor F := isoMk F.toFunctor.rightUnitor

section Bicategory

variable {C D E E' : LinCat.{w, v, u} R}

@[simp]
theorem id_toFunctor (C : LinCat.{w, v, u} R) : (𝟙 C : C ⟶ C).toFunctor = 𝟭 C :=
  rfl

@[simp]
theorem comp_toFunctor (F : C ⟶ D) (G : D ⟶ E) :
    (F ≫ G).toFunctor = F.toFunctor ⋙ G.toFunctor :=
  rfl

@[simp]
theorem whiskerLeft_hom (F : C ⟶ D) {G H : D ⟶ E} (η : G ⟶ H) :
    (F ◁ η).hom = Functor.whiskerLeft F.toFunctor η.hom :=
  rfl

@[simp]
theorem whiskerRight_hom {F G : C ⟶ D} (η : F ⟶ G) (H : D ⟶ E) :
    (η ▷ H).hom = Functor.whiskerRight η.hom H.toFunctor :=
  rfl

@[simp]
theorem associator_hom_hom (F : C ⟶ D) (G : D ⟶ E) (H : E ⟶ E') :
    (α_ F G H).hom.hom = (Functor.associator F.toFunctor G.toFunctor H.toFunctor).hom :=
  rfl

@[simp]
theorem associator_inv_hom (F : C ⟶ D) (G : D ⟶ E) (H : E ⟶ E') :
    (α_ F G H).inv.hom = (Functor.associator F.toFunctor G.toFunctor H.toFunctor).inv :=
  rfl

@[simp]
theorem leftUnitor_hom_hom (F : C ⟶ D) : (λ_ F).hom.hom = F.toFunctor.leftUnitor.hom :=
  rfl

@[simp]
theorem leftUnitor_inv_hom (F : C ⟶ D) : (λ_ F).inv.hom = F.toFunctor.leftUnitor.inv :=
  rfl

@[simp]
theorem rightUnitor_hom_hom (F : C ⟶ D) : (ρ_ F).hom.hom = F.toFunctor.rightUnitor.hom :=
  rfl

@[simp]
theorem rightUnitor_inv_hom (F : C ⟶ D) : (ρ_ F).inv.hom = F.toFunctor.rightUnitor.inv :=
  rfl

@[simp]
theorem eqToHom_hom {F G : C ⟶ D} (h : F = G) :
    (eqToHom h).hom = eqToHom (congrArg Hom.toFunctor h) := by
  subst h
  rfl

end Bicategory

/-- `LinCat R` is a strict bicategory. -/
instance strict : Bicategory.Strict (LinCat.{w, v, u} R) where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Whiskering in `LinCat R` is additive: on the right because the `1`-morphisms are additive
functors. -/
instance locallyPreadditive : LocallyPreadditive (LinCat.{w, v, u} R) where

/-- Whiskering in `LinCat R` is `R`-linear: on the right because the `1`-morphisms are
`R`-linear functors. -/
instance locallyLinear : LocallyLinear R (LinCat.{w, v, u} R) where

/-- The forgetful strict pseudofunctor from `R`-linear categories to categories, which forgets
the linear structures of the objects and `1`-morphisms. -/
@[simps! obj map map₂]
def forget : StrictPseudofunctor (LinCat.{w, v, u} R) Cat.{v, u} :=
  StrictPseudofunctor.mk'
    { obj C := Cat.of C
      map F := F.toFunctor.toCatHom
      map₂ η := η.hom.toCatHom₂ }

/-- A `1`-morphism of `LinCat R` is determined by its image in `Cat`. -/
theorem forget_map_injective {C D : LinCat.{w, v, u} R} :
    Function.Injective (forget.map : (C ⟶ D) → _) := by
  intro F G h
  exact hom_ext (congrArg Cat.Hom.toFunctor h)

/-- Every natural transformation between `R`-linear functors is a `2`-morphism of `LinCat R`. -/
instance forget_mapFunctor_full (C D : LinCat.{w, v, u} R) : (forget.mapFunctor C D).Full where
  map_surjective {_ _} η := ⟨homMk η.toNatTrans, rfl⟩

/-- A `2`-morphism of `LinCat R` is determined by its natural transformation. -/
instance forget_mapFunctor_faithful (C D : LinCat.{w, v, u} R) :
    (forget.mapFunctor C D).Faithful where
  map_injective h := hom₂_ext (congrArg Cat.Hom₂.toNatTrans h)

end LinCat

end TauCeti
