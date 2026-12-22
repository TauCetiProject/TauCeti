/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.Pi
public import TauCeti.CategoryTheory.Monoidal.PicardGroupoid

/-!
# Strictly commutative Picard structures on stacks

Let `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` be a pseudofunctor, for instance a stack on a site. A strictly
commutative Picard structure on `F` makes every fibre `F.obj X` a Picard groupoid whose braiding
satisfies `β_ x x = 𝟙`, and every restriction functor `F.map f` a symmetric monoidal functor, such
that the comparisons `F.map (𝟙 X) ≅ 𝟭` and `F.map (f ≫ g) ≅ F.map f ⋙ F.map g` are monoidal. When
`F` is a stack, this is Deligne's notion of a strictly commutative Picard stack.

The addition of the fibres is a morphism `StrictPicard.add F : F × F ⟶ F` of pseudofunctors and
their zero objects are a morphism `StrictPicard.zero F : terminal ⟶ F`. An additive morphism
`η : F ⟶ G` (`StrictPicardMap η`) commutes with these up to the specified invertible modifications
`StrictPicardMap.addIso` and `StrictPicardMap.zeroIso`.

The stack condition is not part of the structure.

## Main declarations

* `TauCeti.Stack.StrictPicard`: strictly commutative Picard structures.
* `TauCeti.Stack.StrictPicard.add`, `TauCeti.Stack.StrictPicard.zero`: addition and zero as
  morphisms of pseudofunctors.
* `TauCeti.Stack.StrictPicardMap`: additive structures on morphisms.
* `TauCeti.Stack.StrictPicardMap.addIso`, `TauCeti.Stack.StrictPicardMap.zeroIso`: an additive
  morphism commutes with addition and zero.

## References

* P. Deligne, *La formule de dualité globale*, SGA 4, Exposé XVIII, §1.4.
-/

universe v' u' v u

open CategoryTheory Bicategory Opposite MonoidalCategory Functor.LaxMonoidal
open scoped Pseudofunctor.StrongTrans

@[expose] public section

namespace TauCeti.Stack

variable {C : Type u} [Category.{v} C]

/-- A *strictly commutative Picard structure* on a pseudofunctor `F`: addition makes every fibre of
`F` a Picard groupoid in which the braiding of an object with itself is the identity, the
restriction functors are symmetric monoidal, and the comparisons `F.map (𝟙 X) ≅ 𝟭` and
`F.map (f ≫ g) ≅ F.map f ⋙ F.map g` are monoidal. -/
class StrictPicard (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}) where
  /-- The addition on the fibres. -/
  monoidalObj (X : LocallyDiscrete Cᵒᵖ) : MonoidalCategory (F.obj X)
  /-- The commutativity of the addition on the fibres. -/
  symmetricObj (X : LocallyDiscrete Cᵒᵖ) : SymmetricCategory (F.obj X)
  /-- The fibres are Picard groupoids. -/
  picardObj (X : LocallyDiscrete Cᵒᵖ) : PicardGroupoid (F.obj X)
  /-- Commutativity is strict: the braiding of an object with itself is the identity. -/
  braiding_self_hom {X : LocallyDiscrete Cᵒᵖ} (x : F.obj X) : (β_ x x).hom = 𝟙 (x ⊗ x)
  /-- Restriction preserves addition. -/
  braidedMap {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) : (F.map f).toFunctor.Braided
  /-- The unit comparison of `F` preserves zero. -/
  ε_comp_mapId_hom_app (X : LocallyDiscrete Cᵒᵖ) :
    ε (F.map (𝟙 X)).toFunctor ≫ (F.mapId X).hom.toNatTrans.app (𝟙_ (F.obj X)) = 𝟙 _
  /-- The unit comparison of `F` preserves addition. -/
  μ_comp_mapId_hom_app {X : LocallyDiscrete Cᵒᵖ} (x y : F.obj X) :
    μ (F.map (𝟙 X)).toFunctor x y ≫ (F.mapId X).hom.toNatTrans.app (x ⊗ y) =
      (F.mapId X).hom.toNatTrans.app x ⊗ₘ (F.mapId X).hom.toNatTrans.app y
  /-- The composition comparison of `F` preserves zero. -/
  ε_comp_mapComp_hom_app {X Y Z : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ε (F.map (f ≫ g)).toFunctor ≫ (F.mapComp f g).hom.toNatTrans.app (𝟙_ (F.obj X)) =
      ε (F.map g).toFunctor ≫ (F.map g).toFunctor.map (ε (F.map f).toFunctor)
  /-- The composition comparison of `F` preserves addition. -/
  μ_comp_mapComp_hom_app {X Y Z : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) (x y : F.obj X) :
    μ (F.map (f ≫ g)).toFunctor x y ≫ (F.mapComp f g).hom.toNatTrans.app (x ⊗ y) =
      ((F.mapComp f g).hom.toNatTrans.app x ⊗ₘ (F.mapComp f g).hom.toNatTrans.app y) ≫
        μ (F.map g).toFunctor _ _ ≫ (F.map g).toFunctor.map (μ (F.map f).toFunctor x y)

attribute [instance_reducible, instance] StrictPicard.monoidalObj StrictPicard.symmetricObj
  StrictPicard.braidedMap
attribute [instance] StrictPicard.picardObj

namespace StrictPicard

variable (F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}) [StrictPicard F] [StrictPicard G]

/-- Addition on the fibres, as a functor. -/
abbrev addApp (X : LocallyDiscrete Cᵒᵖ) : (∀ _ : Fin 2, F.obj X) ⥤ F.obj X where
  obj x := x 0 ⊗ x 1
  map φ := φ 0 ⊗ₘ φ 1
  map_id _ := id_tensorHom_id _ _
  map_comp _ _ := (tensorHom_comp_tensorHom _ _ _ _).symm

/-- Restriction along `f` commutes with addition, by its tensorators. -/
@[simps!]
def addNaturality {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) :
    ((pi fun _ : Fin 2 ↦ F).map f).toFunctor ⋙ addApp F Y ≅ addApp F X ⋙ (F.map f).toFunctor :=
  NatIso.ofComponents (fun x ↦ Functor.Monoidal.μIso (F.map f).toFunctor (x 0) (x 1))
    (fun φ ↦ μ_natural (F.map f).toFunctor (φ 0) (φ 1))

omit [StrictPicard F] in
/-- The unit comparison of `F × F` has the unit comparisons of `F` as components. -/
lemma pi_mapId_hom_app_apply {X : LocallyDiscrete Cᵒᵖ}
    (x : (pi fun _ : Fin 2 ↦ F).obj X) (i : Fin 2) :
    ((pi fun _ : Fin 2 ↦ F).mapId X).hom.toNatTrans.app x i =
      (F.mapId X).hom.toNatTrans.app (x i) := by
  have := pi.mapId'_hom_app_apply (F := fun _ : Fin 2 ↦ F) (𝟙 X) rfl x i
  rwa [Pseudofunctor.mapId'_eq_mapId, Pseudofunctor.mapId'_eq_mapId] at this

omit [StrictPicard F] in
/-- The composition comparison of `F × F` has the composition comparisons of `F` as components. -/
lemma pi_mapComp_hom_app_apply {X Y Z : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : (pi fun _ : Fin 2 ↦ F).obj X) (i : Fin 2) :
    ((pi fun _ : Fin 2 ↦ F).mapComp f g).hom.toNatTrans.app x i =
      (F.mapComp f g).hom.toNatTrans.app (x i) := by
  have := pi.mapComp'_hom_app_apply (F := fun _ : Fin 2 ↦ F) f g _ rfl x i
  rwa [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp] at this

/-- The addition `F × F ⟶ F` of a strictly commutative Picard structure. -/
def add : (pi fun _ : Fin 2 ↦ F) ⟶ F where
  app X := (addApp F X).toCatHom
  naturality f := Cat.Hom.isoMk (addNaturality F f)
  naturality_naturality η := Pseudofunctor.naturality_naturality_of_locallyDiscrete
    (pi fun _ : Fin 2 ↦ F) F (fun X ↦ (addApp F X).toCatHom)
    (fun f ↦ Cat.Hom.isoMk (addNaturality F f)) η
  naturality_id _ :=
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_leftUnitor_hom_comp_rightUnitor_inv _ _ _ fun x ↦
      (μ_comp_mapId_hom_app (x 0) (x 1)).trans (congrArg₂ (· ⊗ₘ ·)
        (pi_mapId_hom_app_apply F x 0).symm (pi_mapId_hom_app_apply F x 1).symm)
  naturality_comp f g :=
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_associators _ _ _ _ _ fun x ↦
      (μ_comp_mapComp_hom_app f g (x 0) (x 1)).trans (congrArg (· ≫ _) (congrArg₂ (· ⊗ₘ ·)
        (pi_mapComp_hom_app_apply F f g x 0).symm (pi_mapComp_hom_app_apply F f g x 1).symm))

/-- Restriction along `f` preserves the zero object, by its unit comparison. -/
@[simps!]
def zeroNaturality {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) :
    ((terminal.{u', v'} (C := C)).map f).toFunctor ⋙ (Functor.const _).obj (𝟙_ (F.obj Y)) ≅
      (Functor.const _).obj (𝟙_ (F.obj X)) ⋙ (F.map f).toFunctor :=
  NatIso.ofComponents (fun _ ↦ Functor.Monoidal.εIso (F.map f).toFunctor)
    (fun _ ↦ (Category.id_comp _).trans ((Category.comp_id _).symm.trans
      (congrArg (_ ≫ ·) ((F.map f).toFunctor.map_id _).symm)))

/-- The zero section `terminal ⟶ F` of a strictly commutative Picard structure. -/
def zero : terminal ⟶ F where
  app X := ((Functor.const _).obj (𝟙_ (F.obj X))).toCatHom
  naturality f := Cat.Hom.isoMk (zeroNaturality F f)
  naturality_naturality η := Pseudofunctor.naturality_naturality_of_locallyDiscrete
    (terminal (C := C)) F (fun X ↦ ((Functor.const _).obj (𝟙_ (F.obj X))).toCatHom)
    (fun f ↦ Cat.Hom.isoMk (zeroNaturality F f)) η
  naturality_id X :=
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_leftUnitor_hom_comp_rightUnitor_inv _ _ _ fun _ ↦
      ε_comp_mapId_hom_app X
  naturality_comp f g :=
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_associators _ _ _ _ _ fun _ ↦
      (ε_comp_mapComp_hom_app f g).trans (Category.id_comp _).symm

/-- The component of `add F` over `X` is the addition of the fibre. -/
@[simp]
lemma add_app_toFunctor (X : LocallyDiscrete Cᵒᵖ) : ((add F).app X).toFunctor = addApp F X :=
  rfl

/-- The naturality isomorphisms of `add F` are the tensorators of the restriction functors. -/
@[simp]
lemma add_naturality_hom_app {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) (x : ∀ _ : Fin 2, F.obj X) :
    ((add F).naturality f).hom.toNatTrans.app x = μ (F.map f).toFunctor (x 0) (x 1) :=
  rfl

/-- The component of `zero F` over `X` is the zero object of the fibre. -/
@[simp]
lemma zero_app_toFunctor_obj (X : LocallyDiscrete Cᵒᵖ) (x : (terminal (C := C)).obj X) :
    ((zero F).app X).toFunctor.obj x = 𝟙_ (F.obj X) :=
  rfl

/-- The naturality isomorphisms of `zero F` are the unit comparisons of the restriction
functors. -/
@[simp]
lemma zero_naturality_hom_app {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y)
    (x : (terminal (C := C)).obj X) :
    ((zero F).naturality f).hom.toNatTrans.app x = ε (F.map f).toFunctor :=
  rfl

end StrictPicard

/-- An additive structure on a morphism `η : F ⟶ G` between pseudofunctors with strictly commutative
Picard structures: its components are symmetric monoidal functors and its naturality isomorphisms
are monoidal. -/
class StrictPicardMap {F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}} [StrictPicard F]
    [StrictPicard G] (η : F ⟶ G) where
  /-- The components preserve addition. -/
  braidedApp (X : LocallyDiscrete Cᵒᵖ) : (η.app X).toFunctor.Braided
  /-- The naturality isomorphisms preserve zero. -/
  ε_comp_naturality_hom_app {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) :
    ε (η.app Y).toFunctor ≫ (η.app Y).toFunctor.map (ε (F.map f).toFunctor) ≫
        (η.naturality f).hom.toNatTrans.app (𝟙_ (F.obj X)) =
      ε (G.map f).toFunctor ≫ (G.map f).toFunctor.map (ε (η.app X).toFunctor)
  /-- The naturality isomorphisms preserve addition. -/
  μ_comp_naturality_hom_app {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) (x y : F.obj X) :
    μ (η.app Y).toFunctor _ _ ≫ (η.app Y).toFunctor.map (μ (F.map f).toFunctor x y) ≫
        (η.naturality f).hom.toNatTrans.app (x ⊗ y) =
      ((η.naturality f).hom.toNatTrans.app x ⊗ₘ (η.naturality f).hom.toNatTrans.app y) ≫
        μ (G.map f).toFunctor _ _ ≫ (G.map f).toFunctor.map (μ (η.app X).toFunctor x y)

attribute [instance_reducible, instance] StrictPicardMap.braidedApp

namespace StrictPicardMap

variable {F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}} [StrictPicard F]
  [StrictPicard G] (η : F ⟶ G) [StrictPicardMap η]

omit [StrictPicard F] [StrictPicard G] [StrictPicardMap η] in
/-- The naturality isomorphisms of `η × η` have those of `η` as components. -/
lemma piMap_naturality_hom_app {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y)
    (x : (pi fun _ : Fin 2 ↦ F).obj X) (i : Fin 2) :
    ((piMap fun _ : Fin 2 ↦ η).naturality f).hom.toNatTrans.app x i =
      (η.naturality f).hom.toNatTrans.app (x i) :=
  (Pseudofunctor.StrongTrans.comp_naturality_hom_app (pi.π (fun _ : Fin 2 ↦ F) i) η f x).trans
    ((congrArg (· ≫ _) ((η.app Y).toFunctor.map_id _)).trans (Category.id_comp _))

/-- The component of `η` over `X` commutes with addition, by its tensorators. -/
def addAppIso (X : LocallyDiscrete Cᵒᵖ) :
    (Functor.pi fun _ : Fin 2 ↦ (η.app X).toFunctor) ⋙ StrictPicard.addApp G X ≅
      StrictPicard.addApp F X ⋙ (η.app X).toFunctor :=
  NatIso.ofComponents (fun x ↦ Functor.Monoidal.μIso (η.app X).toFunctor (x 0) (x 1))
    (fun φ ↦ μ_natural (η.app X).toFunctor (φ 0) (φ 1))

/-- An additive morphism `η` commutes with addition: `η x + η y ≅ η (x + y)`. -/
def addIso : piMap (fun _ : Fin 2 ↦ η) ≫ StrictPicard.add G ≅ StrictPicard.add F ≫ η :=
  Pseudofunctor.StrongTrans.isoMk (fun X ↦ Cat.Hom.isoMk (addAppIso η X)) (fun {X Y} f ↦ by
    refine Cat.whiskerLeft_comp_eq_comp_whiskerRight _ _ _ _ fun x ↦ ?_
    refine (congrArg (μ (η.app Y).toFunctor _ _ ≫ ·)
      (Pseudofunctor.StrongTrans.comp_naturality_hom_app (StrictPicard.add F) η f x)).trans
      (.trans ?_ (congrArg (· ≫ (G.map f).toFunctor.map (μ (η.app X).toFunctor (x 0) (x 1)))
        (Pseudofunctor.StrongTrans.comp_naturality_hom_app (piMap fun _ : Fin 2 ↦ η)
          (StrictPicard.add G) f x)).symm)
    refine (μ_comp_naturality_hom_app (η := η) f (x 0) (x 1)).trans
      (.trans (Category.assoc _ _ _).symm (congrArg (fun φ ↦ (φ ≫ _) ≫ _)
        (congrArg₂ (· ⊗ₘ ·) (piMap_naturality_hom_app η f x 0).symm
          (piMap_naturality_hom_app η f x 1).symm))))

/-- The component of `η` over `X` preserves the zero object, by its unit comparison. -/
def zeroAppIso (X : LocallyDiscrete Cᵒᵖ) :
    (Functor.const ((terminal.{u', v'} (C := C)).obj X)).obj (𝟙_ (G.obj X)) ≅
      (Functor.const _).obj (𝟙_ (F.obj X)) ⋙ (η.app X).toFunctor :=
  NatIso.ofComponents (fun _ ↦ Functor.Monoidal.εIso (η.app X).toFunctor)
    (fun _ ↦ (Category.id_comp _).trans ((Category.comp_id _).symm.trans
      (congrArg (_ ≫ ·) ((η.app X).toFunctor.map_id _).symm)))

/-- An additive morphism `η` commutes with the zero sections: `0 ≅ η 0`. -/
def zeroIso : StrictPicard.zero G ≅ StrictPicard.zero F ≫ η :=
  Pseudofunctor.StrongTrans.isoMk (fun X ↦ Cat.Hom.isoMk (zeroAppIso η X)) (fun {X Y} f ↦ by
    ext x
    -- As in `addIso`, the components of `zero` and of `zeroAppIso` are unit comparisons.
    change ε (η.app Y).toFunctor ≫ 𝟙 _ ≫ (η.app Y).toFunctor.map (ε (F.map f).toFunctor) ≫
        𝟙 _ ≫ (η.naturality f).hom.toNatTrans.app (𝟙_ (F.obj X)) ≫ 𝟙 _ =
      ε (G.map f).toFunctor ≫ (G.map f).toFunctor.map (ε (η.app X).toFunctor)
    simpa only [Category.id_comp, Category.comp_id, Category.assoc] using
      ε_comp_naturality_hom_app (η := η) f)

/-- The components of `addIso η` are the tensorators of the components of `η`. -/
@[simp]
lemma addIso_hom_as_app_app (X : LocallyDiscrete Cᵒᵖ) (x : ∀ _ : Fin 2, F.obj X) :
    ((addIso η).hom.as.app X).toNatTrans.app x = μ (η.app X).toFunctor (x 0) (x 1) :=
  rfl

/-- The components of `zeroIso η` are the unit comparisons of the components of `η`. -/
@[simp]
lemma zeroIso_hom_as_app_app (X : LocallyDiscrete Cᵒᵖ) (x : (terminal (C := C)).obj X) :
    ((zeroIso η).hom.as.app X).toNatTrans.app x = ε (η.app X).toFunctor :=
  rfl

end StrictPicardMap

end TauCeti.Stack

end
