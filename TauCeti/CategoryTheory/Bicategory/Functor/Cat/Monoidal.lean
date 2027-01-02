/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import TauCeti.CategoryTheory.Monoidal.Functor.TensorObjHom
public import TauCeti.CategoryTheory.Monoidal.Subcategory

/-!
# Pseudofunctors with values in monoidal categories

Let `F` be a pseudofunctor to `Cat` whose values `F.obj X` are monoidal categories and whose
functors `F.map f` are strong monoidal. We say that `F` is monoidal
(`CategoryTheory.Pseudofunctor.IsMonoidal`) if the natural transformations `F.map₂ η` and the
isomorphisms `F.mapId X` and `F.mapComp f g` are monoidal. The condition on `F.map₂ η` holds
automatically if the source of `F` is locally discrete. The main example is the pullback of modules
on schemes.

The equations for `F.mapId X` and `F.mapComp f g` are stated for the morphisms `ε` and `μ`. For the
flexible comparison `F.mapComp'` we also give the forms that move a structure morphism of `F.map f`
across the comparison or its inverse. A full sub-pseudofunctor given by a monoidal property of
objects is again monoidal if `F` is.

## Main definitions

* `CategoryTheory.Pseudofunctor.IsMonoidal`: the natural transformations `F.map₂ η` and the
  coherence isomorphisms of `F` are monoidal.

## Main results

* `CategoryTheory.PrelaxFunctor.isMonoidal_map₂_of_isLocallyDiscrete`: if the source of a prelax
  functor `F` is locally discrete and the functors `F.map f` are lax monoidal, then `F.map₂ η` is
  monoidal.
* `CategoryTheory.Pseudofunctor.IsMonoidal.of_natTrans`: it suffices that the natural
  transformations underlying `F.map₂ η`, `F.mapId X` and `F.mapComp f g` are monoidal.
* `CategoryTheory.Pseudofunctor.isMonoidal_mapId_hom` and
  `CategoryTheory.Pseudofunctor.isMonoidal_mapComp_hom`: conversely, the coherence isomorphisms of a
  monoidal pseudofunctor are monoidal natural transformations.
* `CategoryTheory.Pseudofunctor.isMonoidal_mapComp'_inv_comp_mapComp'_hom`: for two factorizations
  of a morphism, the comparison between the two composites of pullback functors is monoidal. Its
  components at the unit and at a tensor product are computed in
  `CategoryTheory.Pseudofunctor.map_η_comp_η_comp_ε_eq_mapComp'_inv_app_comp_hom_app` and
  `CategoryTheory.Pseudofunctor.map_δ_comp_tensorObjHom_mapComp'_inv_app_comp_hom_app`.
* `CategoryTheory.Pseudofunctor.μ_comp_mapComp'_hom_app` and
  `CategoryTheory.Pseudofunctor.map_μ_comp_mapComp'_inv_app`: compatibility of `F.mapComp'` with
  tensor products.
* `CategoryTheory.Pseudofunctor.ObjectProperty.isMonoidal_fullsubcategory`: if `F` is monoidal, a
  monoidal property of objects gives a monoidal sub-pseudofunctor.
-/

public section

namespace CategoryTheory

open Bicategory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

universe w v v' u u'

variable {B : Type u} [Bicategory.{w, v} B]

/-- Let `F` be a prelax functor to `Cat`, with monoidal categories `F.obj X` and lax monoidal
functors `F.map f`. If its source is locally discrete, then `F.map₂ η` is monoidal for every
`2`-morphism `η`. -/
instance PrelaxFunctor.isMonoidal_map₂_of_isLocallyDiscrete [IsLocallyDiscrete B]
    (F : PrelaxFunctor B Cat.{v', u'}) [∀ X, MonoidalCategory (F.obj X)]
    [∀ {X Y : B} (f : X ⟶ Y), (F.map f).toFunctor.LaxMonoidal] {X Y : B} {f g : X ⟶ Y}
    (η : f ⟶ g) : NatTrans.IsMonoidal (F.map₂ η).toNatTrans := by
  obtain rfl := obj_ext_of_isDiscrete η
  rw [Subsingleton.elim η (𝟙 f), F.map₂_id, Cat.Hom.toNatTrans_id]
  infer_instance

namespace Pseudofunctor

section IsMonoidal

variable (F : B ⥤ᵖ Cat.{v', u'})
  [∀ X, MonoidalCategory (F.obj X)] [∀ {X Y : B} (f : X ⟶ Y), (F.map f).toFunctor.Monoidal]

/-- A pseudofunctor `F` to `Cat`, with monoidal categories `F.obj X` and strong monoidal functors
`F.map f`, is **monoidal** if the natural transformations `F.map₂ η` and the coherence isomorphisms
`F.map (𝟙 X) ≅ 𝟭` and `F.map (f ≫ g) ≅ F.map f ⋙ F.map g` are compatible with units and tensor
products. -/
class IsMonoidal : Prop where
  /-- `F.map₂ η` is a monoidal natural transformation. -/
  isMonoidal_map₂ {X Y : B} {f g : X ⟶ Y} (η : f ⟶ g) :
    NatTrans.IsMonoidal (F.map₂ η).toNatTrans := by infer_instance
  /-- `F.mapId X` is compatible with the units. -/
  ε_comp_mapId_hom_app (X : B) :
    ε (F.map (𝟙 X)).toFunctor ≫ (F.mapId X).hom.toNatTrans.app (𝟙_ (F.obj X)) = 𝟙 _
  /-- `F.mapId X` is compatible with tensor products. -/
  μ_comp_mapId_hom_app {X : B} (M N : F.obj X) :
    μ (F.map (𝟙 X)).toFunctor M N ≫ (F.mapId X).hom.toNatTrans.app (M ⊗ N) =
      ((F.mapId X).hom.toNatTrans.app M ⊗ₘ (F.mapId X).hom.toNatTrans.app N :
        _ ⟶ (M ⊗ N : F.obj X))
  /-- `F.mapComp f g` is compatible with the units. -/
  ε_comp_mapComp_hom_app {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ε (F.map (f ≫ g)).toFunctor ≫ (F.mapComp f g).hom.toNatTrans.app (𝟙_ (F.obj X)) =
      ε (F.map g).toFunctor ≫ (F.map g).toFunctor.map (ε (F.map f).toFunctor)
  /-- `F.mapComp f g` is compatible with tensor products. -/
  μ_comp_mapComp_hom_app {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) (M N : F.obj X) :
    μ (F.map (f ≫ g)).toFunctor M N ≫ (F.mapComp f g).hom.toNatTrans.app (M ⊗ N) =
      ((F.mapComp f g).hom.toNatTrans.app M ⊗ₘ (F.mapComp f g).hom.toNatTrans.app N) ≫
        μ (F.map g).toFunctor _ _ ≫ (F.map g).toFunctor.map (μ (F.map f).toFunctor M N)

namespace IsMonoidal

attribute [reassoc (attr := simp)] ε_comp_mapId_hom_app μ_comp_mapId_hom_app
  ε_comp_mapComp_hom_app μ_comp_mapComp_hom_app

attribute [instance] isMonoidal_map₂

variable {F} in
/-- A pseudofunctor `F` to `Cat`, with monoidal categories `F.obj X` and strong monoidal functors
`F.map f`, is monoidal if the natural transformations underlying `F.map₂ η`, `F.mapId X` and
`F.mapComp f g` are monoidal. Here the identity functors and the composites `F.map f ⋙ F.map g`
have their standard monoidal structures. The condition on `F.map₂ η` can be omitted if instance
search finds it, for instance if the source of `F` is locally discrete. -/
lemma of_natTrans
    (hId : ∀ X, NatTrans.IsMonoidal (F₂ := 𝟭 (F.obj X)) (F.mapId X).hom.toNatTrans)
    (hComp : ∀ {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z), NatTrans.IsMonoidal
      (F₂ := (F.map f).toFunctor ⋙ (F.map g).toFunctor) (F.mapComp f g).hom.toNatTrans)
    (hMap₂ : ∀ {X Y : B} {f g : X ⟶ Y} (η : f ⟶ g),
      NatTrans.IsMonoidal (F.map₂ η).toNatTrans := by infer_instance) :
    F.IsMonoidal where
  isMonoidal_map₂ := hMap₂
  ε_comp_mapId_hom_app X := (hId X).unit.trans Functor.LaxMonoidal.id_ε
  μ_comp_mapId_hom_app {X} M N := ((hId X).tensor M N).trans <|
    (congrArg (_ ≫ ·) (Functor.LaxMonoidal.id_μ M N)).trans (Category.comp_id _)
  ε_comp_mapComp_hom_app f g := (hComp f g).unit.trans (Functor.LaxMonoidal.comp_ε _ _)
  μ_comp_mapComp_hom_app f g M N :=
    ((hComp f g).tensor M N).trans (congrArg (_ ≫ ·) (Functor.LaxMonoidal.comp_μ _ _ M N))

end IsMonoidal

variable {F} [F.IsMonoidal]

/-- The unit isomorphism `F.map (𝟙 X) ≅ 𝟭` of a monoidal pseudofunctor is monoidal. -/
lemma isMonoidal_mapId_hom (X : B) :
    NatTrans.IsMonoidal (F₂ := 𝟭 (F.obj X)) (F.mapId X).hom.toNatTrans where
  unit := (IsMonoidal.ε_comp_mapId_hom_app X).trans Functor.LaxMonoidal.id_ε.symm
  tensor M N := (IsMonoidal.μ_comp_mapId_hom_app M N).trans <| .symm <|
    (congrArg (_ ≫ ·) (Functor.LaxMonoidal.id_μ M N)).trans (Category.comp_id _)

/-- The composition isomorphism `F.map (f ≫ g) ≅ F.map f ⋙ F.map g` of a monoidal pseudofunctor is
monoidal. -/
lemma isMonoidal_mapComp_hom {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    NatTrans.IsMonoidal (F₂ := (F.map f).toFunctor ⋙ (F.map g).toFunctor)
      (F.mapComp f g).hom.toNatTrans where
  unit := (IsMonoidal.ε_comp_mapComp_hom_app f g).trans (Functor.LaxMonoidal.comp_ε _ _).symm
  tensor M N := (IsMonoidal.μ_comp_mapComp_hom_app f g M N).trans
    (congrArg (_ ≫ ·) (Functor.LaxMonoidal.comp_μ _ _ M N)).symm

section mapComp'

variable {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg)

/-- The comparison `F.mapComp' f g fg h` is a monoidal natural transformation. -/
lemma isMonoidal_mapComp'_hom :
    NatTrans.IsMonoidal (F₂ := (F.map f).toFunctor ⋙ (F.map g).toFunctor)
      (F.mapComp' f g fg h).hom.toNatTrans := by
  subst h
  rw [mapComp'_eq_mapComp]
  exact isMonoidal_mapComp_hom f g

/-- The inverse of the comparison `F.mapComp' f g fg h` is a monoidal natural transformation. -/
lemma isMonoidal_mapComp'_inv :
    NatTrans.IsMonoidal (F₁ := (F.map f).toFunctor ⋙ (F.map g).toFunctor)
      (F.mapComp' f g fg h).inv.toNatTrans :=
  let e : (F.map fg).toFunctor ≅ (F.map f).toFunctor ⋙ (F.map g).toFunctor :=
    Cat.Hom.toNatIso (F.mapComp' f g fg h)
  have : NatTrans.IsMonoidal e.hom := isMonoidal_mapComp'_hom f g fg h
  inferInstanceAs (NatTrans.IsMonoidal e.inv)

/-- The comparison `F.mapComp' f g fg h` is compatible with the units. -/
@[reassoc (attr := simp)]
lemma ε_comp_mapComp'_hom_app :
    ε (F.map fg).toFunctor ≫ (F.mapComp' f g fg h).hom.toNatTrans.app (𝟙_ (F.obj X)) =
      ε (F.map g).toFunctor ≫ (F.map g).toFunctor.map (ε (F.map f).toFunctor) := by
  subst h
  rw [mapComp'_eq_mapComp, IsMonoidal.ε_comp_mapComp_hom_app]

/-- The comparison `F.mapComp' f g fg h` is compatible with tensor products. -/
@[reassoc (attr := simp)]
lemma μ_comp_mapComp'_hom_app (M N : F.obj X) :
    μ (F.map fg).toFunctor M N ≫ (F.mapComp' f g fg h).hom.toNatTrans.app (M ⊗ N) =
      ((F.mapComp' f g fg h).hom.toNatTrans.app M ⊗ₘ
          (F.mapComp' f g fg h).hom.toNatTrans.app N) ≫
        μ (F.map g).toFunctor _ _ ≫ (F.map g).toFunctor.map (μ (F.map f).toFunctor M N) := by
  subst h
  rw [mapComp'_eq_mapComp, IsMonoidal.μ_comp_mapComp_hom_app]

/-- The form of `ε_comp_mapComp'_hom_app` for the inverse unit comparisons. -/
@[reassoc (attr := simp)]
lemma mapComp'_hom_app_tensorUnit_comp_map_η :
    (F.mapComp' f g fg h).hom.toNatTrans.app (𝟙_ (F.obj X)) ≫
        (F.map g).toFunctor.map (η (F.map f).toFunctor) =
      η (F.map fg).toFunctor ≫ ε (F.map g).toFunctor := by
  rw [← cancel_epi (ε (F.map fg).toFunctor), ε_comp_mapComp'_hom_app_assoc]
  simp [← Functor.map_comp]

/-- The form of `μ_comp_mapComp'_hom_app` for the inverse tensor comparisons. -/
@[reassoc (attr := simp)]
lemma mapComp'_hom_app_tensor_comp_map_δ (M N : F.obj X) :
    (F.mapComp' f g fg h).hom.toNatTrans.app (M ⊗ N) ≫
        (F.map g).toFunctor.map (δ (F.map f).toFunctor M N) =
      δ (F.map fg).toFunctor M N ≫
        ((F.mapComp' f g fg h).hom.toNatTrans.app M ⊗ₘ
          (F.mapComp' f g fg h).hom.toNatTrans.app N) ≫ μ (F.map g).toFunctor _ _ := by
  rw [← cancel_epi (μ (F.map fg).toFunctor M N), μ_comp_mapComp'_hom_app_assoc]
  simp [← Functor.map_comp]

/-- The inverse of `F.mapComp' f g fg h` is compatible with the units. -/
@[reassoc (attr := simp)]
lemma map_ε_comp_mapComp'_inv_app :
    (F.map g).toFunctor.map (ε (F.map f).toFunctor) ≫
        (F.mapComp' f g fg h).inv.toNatTrans.app (𝟙_ (F.obj X)) =
      η (F.map g).toFunctor ≫ ε (F.map fg).toFunctor := by
  rw [← cancel_epi (ε (F.map g).toFunctor), ← ε_comp_mapComp'_hom_app_assoc f g fg h]
  simp [← Cat.Hom₂.comp_app]

/-- The inverse of `F.mapComp' f g fg h` is compatible with tensor products. -/
@[reassoc (attr := simp)]
lemma map_μ_comp_mapComp'_inv_app (M N : F.obj X) :
    (F.map g).toFunctor.map (μ (F.map f).toFunctor M N) ≫
        (F.mapComp' f g fg h).inv.toNatTrans.app (M ⊗ N) =
      δ (F.map g).toFunctor _ _ ≫
        ((F.mapComp' f g fg h).inv.toNatTrans.app M ⊗ₘ
          (F.mapComp' f g fg h).inv.toNatTrans.app N) ≫ μ (F.map fg).toFunctor M N := by
  rw [← cancel_mono ((F.mapComp' f g fg h).hom.toNatTrans.app (M ⊗ N))]
  simp only [Category.assoc]
  rw [μ_comp_mapComp'_hom_app]
  simp [← Cat.Hom₂.comp_app, tensorHom_comp_tensorHom_assoc]

/-! For two factorizations `f ≫ g = fg = f' ≫ g'` of a morphism, the comparison
`F.map f ⋙ F.map g ⟶ F.map f' ⋙ F.map g'` is monoidal. Its components at the unit and at a tensor
product are therefore given by the general formulas for monoidal natural transformations. -/

section

variable {Y' : B} (f' : X ⟶ Y') (g' : Y' ⟶ Z) (h' : f' ≫ g' = fg)

/-- For two factorizations `f ≫ g = fg = f' ≫ g'` of a morphism, the comparison
`F.map f ⋙ F.map g ⟶ F.map f' ⋙ F.map g'` is a monoidal natural transformation. -/
lemma isMonoidal_mapComp'_inv_comp_mapComp'_hom :
    NatTrans.IsMonoidal (F₁ := (F.map f).toFunctor ⋙ (F.map g).toFunctor)
      (F₂ := (F.map f').toFunctor ⋙ (F.map g').toFunctor)
      ((F.mapComp' f g fg h).inv.toNatTrans ≫ (F.mapComp' f' g' fg h').hom.toNatTrans) :=
  have := isMonoidal_mapComp'_inv (F := F) f g fg h
  have := isMonoidal_mapComp'_hom (F := F) f' g' fg h'
  NatTrans.IsMonoidal.comp _ _

/-- The comparison between the pullbacks along two factorizations of a morphism is, at the unit,
the identification of the pullbacks of the unit. -/
lemma map_η_comp_η_comp_ε_eq_mapComp'_inv_app_comp_hom_app :
    (F.map g).toFunctor.map (η (F.map f).toFunctor) ≫
        η (F.map g).toFunctor ≫ ε (F.map g').toFunctor =
      ((F.mapComp' f g fg h).inv.toNatTrans.app (𝟙_ (F.obj X)) ≫
          (F.mapComp' f' g' fg h').hom.toNatTrans.app (𝟙_ (F.obj X))) ≫
        (F.map g').toFunctor.map (η (F.map f').toFunctor) :=
  have := isMonoidal_mapComp'_inv_comp_mapComp'_hom (F := F) f g fg h f' g' h'
  Functor.map_η_comp_η_comp_ε (H := (F.map f).toFunctor) (K := (F.map f').toFunctor)
    (F := (F.map g).toFunctor) (G := (F.map g').toFunctor)
    ((F.mapComp' f g fg h).inv.toNatTrans ≫ (F.mapComp' f' g' fg h').hom.toNatTrans)

/-- The comparison between the pullbacks along two factorizations of a morphism is, at a tensor
product, the tensor product `CategoryTheory.Functor.tensorObjHom` of its components. -/
lemma map_δ_comp_tensorObjHom_mapComp'_inv_app_comp_hom_app (M N : F.obj X) :
    (F.map g).toFunctor.map (δ (F.map f).toFunctor M N) ≫
        (F.map g).toFunctor.tensorObjHom (F.map g').toFunctor
          ((F.mapComp' f g fg h).inv.toNatTrans.app M ≫
            (F.mapComp' f' g' fg h').hom.toNatTrans.app M)
          ((F.mapComp' f g fg h).inv.toNatTrans.app N ≫
            (F.mapComp' f' g' fg h').hom.toNatTrans.app N) =
      ((F.mapComp' f g fg h).inv.toNatTrans.app (M ⊗ N) ≫
          (F.mapComp' f' g' fg h').hom.toNatTrans.app (M ⊗ N)) ≫
        (F.map g').toFunctor.map (δ (F.map f').toFunctor M N) :=
  have := isMonoidal_mapComp'_inv_comp_mapComp'_hom (F := F) f g fg h f' g' h'
  Functor.map_δ_comp_tensorObjHom_app (H := (F.map f).toFunctor) (K := (F.map f').toFunctor)
    (F := (F.map g).toFunctor) (G := (F.map g').toFunctor)
    ((F.mapComp' f g fg h).inv.toNatTrans ≫ (F.mapComp' f' g' fg h').hom.toNatTrans) M N

end

end mapComp'

end IsMonoidal

namespace ObjectProperty

variable {F : B ⥤ᵖ Cat.{v', u'}} [∀ X, MonoidalCategory (F.obj X)]
  [∀ {X Y : B} (f : X ⟶ Y), (F.map f).toFunctor.Monoidal]
  (P : F.ObjectProperty) [P.IsClosedUnderMapObj]
  [∀ X, CategoryTheory.ObjectProperty.IsMonoidal (P.prop X)]

/-- The full subcategory given by a monoidal property of objects is monoidal. -/
instance monoidalCategoryFullsubcategoryObj (X : B) :
    MonoidalCategory (P.fullsubcategory.obj X) :=
  inferInstanceAs (MonoidalCategory (P.prop X).FullSubcategory)

/-- The restriction of `F.map f` to objects with a monoidal property is strong monoidal. -/
instance monoidalFullsubcategoryMap {X Y : B} (f : X ⟶ Y) :
    (P.fullsubcategory.map f).toFunctor.Monoidal :=
  (P.prop Y).monoidalLift ((P.prop X).ι ⋙ (F.map f).toFunctor) _

/-- The unit comparison of the restriction of `F.map f` is that of `F.map f`. -/
@[simp]
lemma fullsubcategory_map_ε_hom {X Y : B} (f : X ⟶ Y) :
    (ε (P.fullsubcategory.map f).toFunctor).hom = ε (F.map f).toFunctor :=
  -- `P.fullsubcategory.map f` is this lift by definition, here and in the next three lemmas.
  (P.prop Y).lift_ι_comp_ε_hom (P.prop X) (F.map f).toFunctor _

/-- The tensor comparison of the restriction of `F.map f` is that of `F.map f`. -/
@[simp]
lemma fullsubcategory_map_μ_hom {X Y : B} (f : X ⟶ Y) (M N : P.Obj X) :
    (μ (P.fullsubcategory.map f).toFunctor M N).hom = μ (F.map f).toFunctor M.obj N.obj :=
  (P.prop Y).lift_ι_comp_μ_hom (P.prop X) (F.map f).toFunctor _ M N

/-- The inverse unit comparison of the restriction of `F.map f` is that of `F.map f`. -/
@[simp]
lemma fullsubcategory_map_η_hom {X Y : B} (f : X ⟶ Y) :
    (η (P.fullsubcategory.map f).toFunctor).hom = η (F.map f).toFunctor :=
  (P.prop Y).lift_ι_comp_η_hom (P.prop X) (F.map f).toFunctor _

/-- The inverse tensor comparison of the restriction of `F.map f` is that of `F.map f`. -/
@[simp]
lemma fullsubcategory_map_δ_hom {X Y : B} (f : X ⟶ Y) (M N : P.Obj X) :
    (δ (P.fullsubcategory.map f).toFunctor M N).hom = δ (F.map f).toFunctor M.obj N.obj :=
  (P.prop Y).lift_ι_comp_δ_hom (P.prop X) (F.map f).toFunctor _ M N

/-- The restriction of a monoidal pseudofunctor to the objects with a monoidal property is
monoidal. -/
instance isMonoidal_fullsubcategory [F.IsMonoidal] : P.fullsubcategory.IsMonoidal where
  -- Composites, `2`-morphisms and coherence isomorphisms of `P.fullsubcategory` are those of `F` by
  -- definition, so only the structure morphisms of the functors are rewritten.
  isMonoidal_map₂ {_ Y f g} α :=
    { unit := (P.prop Y).hom_ext <|
        (congrArg (· ≫ _) (P.fullsubcategory_map_ε_hom f)).trans <|
          (NatTrans.IsMonoidal.unit (τ := (F.map₂ α).toNatTrans)).trans
            (P.fullsubcategory_map_ε_hom g).symm
      tensor M N := (P.prop Y).hom_ext <|
        (congrArg (· ≫ _) (P.fullsubcategory_map_μ_hom f M N)).trans <|
          (NatTrans.IsMonoidal.tensor (τ := (F.map₂ α).toNatTrans) M.obj N.obj).trans <|
            congrArg (_ ≫ ·) (P.fullsubcategory_map_μ_hom g M N).symm }
  ε_comp_mapId_hom_app X := (P.prop X).hom_ext <|
    (congrArg (· ≫ _) (P.fullsubcategory_map_ε_hom (𝟙 X))).trans (IsMonoidal.ε_comp_mapId_hom_app X)
  μ_comp_mapId_hom_app {X} M N := (P.prop X).hom_ext <|
    (congrArg (· ≫ _) (P.fullsubcategory_map_μ_hom (𝟙 X) M N)).trans
      (IsMonoidal.μ_comp_mapId_hom_app M.obj N.obj)
  ε_comp_mapComp_hom_app {_ _ Z} f g := (P.prop Z).hom_ext <|
    (congrArg (· ≫ _) (P.fullsubcategory_map_ε_hom (f ≫ g))).trans <|
      (IsMonoidal.ε_comp_mapComp_hom_app f g).trans <| .symm <|
        congrArg₂ (· ≫ ·) (P.fullsubcategory_map_ε_hom g)
          (congrArg (F.map g).toFunctor.map (P.fullsubcategory_map_ε_hom f))
  μ_comp_mapComp_hom_app {_ _ Z} f g M N := (P.prop Z).hom_ext <|
    (congrArg (· ≫ _) (P.fullsubcategory_map_μ_hom (f ≫ g) M N)).trans <|
      (IsMonoidal.μ_comp_mapComp_hom_app f g M.obj N.obj).trans <| .symm <| congrArg (_ ≫ ·) <|
        congrArg₂ (· ≫ ·) (P.fullsubcategory_map_μ_hom g _ _)
          (congrArg (F.map g).toFunctor.map (P.fullsubcategory_map_μ_hom f M N))

end ObjectProperty

end Pseudofunctor

end CategoryTheory
