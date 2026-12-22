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

The addition of the fibres is a morphism `StrictlyCommPicard.add F : F × F ⟶ F` of pseudofunctors
and their zero objects are a morphism `StrictlyCommPicard.zero F : terminal ⟶ F`. An additive
morphism `η : F ⟶ G` (`StrictlyCommPicardMap η`) commutes with these up to the specified invertible
modifications `StrictlyCommPicardMap.addIso` and `StrictlyCommPicardMap.zeroIso`.

The stack condition is not part of the structure.

## Main declarations

* `TauCeti.Stack.StrictlyCommPicard`: strictly commutative Picard structures.
* `TauCeti.Stack.StrictlyCommPicard.μPiNatIso`,
  `TauCeti.Stack.StrictlyCommPicard.εConstNatIso`: the comparisons `μ` and `ε` of a monoidal
  functor, as natural isomorphisms.
* `TauCeti.Stack.StrictlyCommPicard.add`, `TauCeti.Stack.StrictlyCommPicard.zero`: addition and
  zero as morphisms of pseudofunctors.
* `TauCeti.Stack.StrictlyCommPicardMap`: additive structures on morphisms.
* `TauCeti.Stack.StrictlyCommPicardMap.addIso`, `TauCeti.Stack.StrictlyCommPicardMap.zeroIso`: an
  additive morphism commutes with addition and zero.

## References

* P. Deligne, *La formule de dualité globale*, SGA 4, Exposé XVIII, §1.4.
-/

universe v' u' v u v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory Bicategory Opposite MonoidalCategory Functor.LaxMonoidal
open scoped Pseudofunctor.StrongTrans

-- The bodies are exposed: the types of the characterizing lemmas `add_naturality_hom_app`,
-- `zero_naturality_hom_app`, `addIso_hom_as_app_app` and `zeroIso_hom_as_app_app` are only
-- well-formed once the components of `add`, `zero`, `addIso` and `zeroIso` unfold, since their
-- sources and targets are the objects `x 0 ⊗ x 1` and `𝟙_ _` given by these components.
@[expose] public section

namespace TauCeti.Stack

variable {C : Type u} [Category.{v} C]

/-- A *strictly commutative Picard structure* on a pseudofunctor `F`: addition makes every fibre of
`F` a Picard groupoid in which the braiding of an object with itself is the identity, the
restriction functors are symmetric monoidal, and the comparisons `F.map (𝟙 X) ≅ 𝟭` and
`F.map (f ≫ g) ≅ F.map f ⋙ F.map g` are monoidal. Only commutativity is strict: associativity and
the unit laws hold up to the coherence isomorphisms of the fibres. -/
class StrictlyCommPicard (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}) where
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

attribute [instance_reducible, instance] StrictlyCommPicard.monoidalObj
  StrictlyCommPicard.symmetricObj StrictlyCommPicard.braidedMap
attribute [instance] StrictlyCommPicard.picardObj

namespace StrictlyCommPicard

section Functor

variable (D : Type u₁) [Category.{v₁} D] [MonoidalCategory D]

/-- The tensor product of a monoidal category, as a functor on pairs of objects written as families
indexed by `Fin 2`. This is `MonoidalCategory.tensor` with `Fin 2 → D` in place of `D × D`. -/
abbrev piTensor : (∀ _ : Fin 2, D) ⥤ D where
  obj x := x 0 ⊗ x 1
  map φ := φ 0 ⊗ₘ φ 1
  map_id _ := id_tensorHom_id _ _
  map_comp _ _ := (tensorHom_comp_tensorHom _ _ _ _).symm

variable {D} {E : Type u₂} [Category.{v₂} E] [MonoidalCategory E] (G : D ⥤ E) [G.Monoidal]

/-- The tensorators `μ` of a monoidal functor, as a natural isomorphism of functors on families
indexed by `Fin 2`. This is `Functor.Monoidal.μNatIso` with `Fin 2 → D` in place of `D × D`. -/
@[simps!]
def μPiNatIso : Functor.pi (fun _ : Fin 2 ↦ G) ⋙ piTensor E ≅ piTensor D ⋙ G :=
  NatIso.ofComponents (fun x ↦ Functor.Monoidal.μIso G (x 0) (x 1))
    (fun φ ↦ μ_natural G (φ 0) (φ 1))

/-- The unit comparison `ε` of a monoidal functor, as an isomorphism of constant functors. -/
@[simps!]
def εConstNatIso (S : Type u₃) [Category.{v₃} S] :
    (Functor.const S).obj (𝟙_ E) ≅ (Functor.const S).obj (𝟙_ D) ⋙ G :=
  NatIso.ofComponents (fun _ ↦ Functor.Monoidal.εIso G) (fun _ ↦ by simp)

end Functor

variable (F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}) [StrictlyCommPicard F]
  [StrictlyCommPicard G]

/-- The addition `F × F ⟶ F` of a strictly commutative Picard structure. -/
def add : (pi fun _ : Fin 2 ↦ F) ⟶ F where
  app X := (piTensor (F.obj X)).toCatHom
  naturality f := Cat.Hom.isoMk (μPiNatIso (F.map f).toFunctor)
  naturality_naturality η := Pseudofunctor.naturality_naturality_of_locallyDiscrete
    (pi fun _ : Fin 2 ↦ F) F (fun X ↦ (piTensor (F.obj X)).toCatHom)
    (fun f ↦ Cat.Hom.isoMk (μPiNatIso (F.map f).toFunctor)) η
  naturality_id _ :=
    -- Up to unfolding `piTensor` and `μPiNatIso`, this is `μ_comp_mapId_hom_app` with the
    -- components of the unit comparison of `F × F` written as those of `F`.
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_leftUnitor_hom_comp_rightUnitor_inv _ _ _ fun x ↦
      (μ_comp_mapId_hom_app (x 0) (x 1)).trans (congrArg₂ (· ⊗ₘ ·)
        (pi.mapId_hom_app_apply _ x 0).symm (pi.mapId_hom_app_apply _ x 1).symm)
  naturality_comp f g :=
    -- Up to unfolding `piTensor` and `μPiNatIso`, this is `μ_comp_mapComp_hom_app` with the
    -- components of the composition comparison of `F × F` written as those of `F`.
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_associators _ _ _ _ _ fun x ↦
      (μ_comp_mapComp_hom_app f g (x 0) (x 1)).trans (congrArg (· ≫ _) (congrArg₂ (· ⊗ₘ ·)
        (pi.mapComp_hom_app_apply _ f g x 0).symm (pi.mapComp_hom_app_apply _ f g x 1).symm))

/-- The zero section `terminal ⟶ F` of a strictly commutative Picard structure. -/
def zero : terminal ⟶ F where
  app X := ((Functor.const _).obj (𝟙_ (F.obj X))).toCatHom
  naturality f := Cat.Hom.isoMk (εConstNatIso (F.map f).toFunctor _)
  naturality_naturality η := Pseudofunctor.naturality_naturality_of_locallyDiscrete
    (terminal (C := C)) F (fun X ↦ ((Functor.const _).obj (𝟙_ (F.obj X))).toCatHom)
    (fun f ↦ Cat.Hom.isoMk (εConstNatIso (F.map f).toFunctor _)) η
  naturality_id X :=
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_leftUnitor_hom_comp_rightUnitor_inv _ _ _ fun _ ↦
      ε_comp_mapId_hom_app X
  naturality_comp f g :=
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_associators _ _ _ _ _ fun _ ↦
      (ε_comp_mapComp_hom_app f g).trans (Category.id_comp _).symm

/-- The component of `add F` over `X` is the addition of the fibre. -/
@[simp]
lemma add_app_toFunctor (X : LocallyDiscrete Cᵒᵖ) :
    ((add F).app X).toFunctor = piTensor (F.obj X) :=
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

end StrictlyCommPicard

/-- An additive structure on a morphism `η : F ⟶ G` between pseudofunctors with strictly commutative
Picard structures: its components are symmetric monoidal functors and its naturality isomorphisms
are monoidal. -/
class StrictlyCommPicardMap {F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}
    [StrictlyCommPicard F] [StrictlyCommPicard G] (η : F ⟶ G) where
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

attribute [instance_reducible, instance] StrictlyCommPicardMap.braidedApp

namespace StrictlyCommPicardMap

open StrictlyCommPicard

variable {F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}} [StrictlyCommPicard F]
  [StrictlyCommPicard G] (η : F ⟶ G) [StrictlyCommPicardMap η]

/-- An additive morphism `η` commutes with addition: `η x + η y ≅ η (x + y)`. -/
def addIso : piMap (fun _ : Fin 2 ↦ η) ≫ add G ≅ add F ≫ η :=
  Pseudofunctor.StrongTrans.isoMk (fun X ↦ Cat.Hom.isoMk (μPiNatIso (η.app X).toFunctor))
    (fun {X Y} f ↦ Cat.whiskerLeft_comp_eq_comp_whiskerRight _ _ _ _ fun x ↦ by
      rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
        Pseudofunctor.StrongTrans.comp_naturality_hom_app]
      -- Up to unfolding `add` and `μPiNatIso`, the goal is `μ_comp_naturality_hom_app` with
      -- the components of the naturality isomorphisms of `η × η` written as those of `η`. This
      -- unfolding is not a rewrite: the components of `Cat.Hom.isoMk` are typed through `add`.
      refine (μ_comp_naturality_hom_app (η := η) f (x 0) (x 1)).trans ?_
      rw [← piMap_naturality_hom_app_apply (fun _ : Fin 2 ↦ η) f x 0,
        ← piMap_naturality_hom_app_apply (fun _ : Fin 2 ↦ η) f x 1, ← Category.assoc]
      rfl)

/-- An additive morphism `η` commutes with the zero sections: `0 ≅ η 0`. -/
def zeroIso : zero G ≅ zero F ≫ η :=
  Pseudofunctor.StrongTrans.isoMk (fun X ↦ Cat.Hom.isoMk (εConstNatIso (η.app X).toFunctor _))
    (fun {X Y} f ↦ Cat.whiskerLeft_comp_eq_comp_whiskerRight _ _ _ _ fun _ ↦ by
      rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
      -- Up to unfolding `zero` and `εConstNatIso`, as for `addIso`, this is
      -- `ε_comp_naturality_hom_app`.
      exact ε_comp_naturality_hom_app (η := η) f)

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

end StrictlyCommPicardMap

end TauCeti.Stack

end
