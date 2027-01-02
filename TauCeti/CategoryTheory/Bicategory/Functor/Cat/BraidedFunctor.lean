/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.Cat.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Braided.Functor

/-!
# Braided functors into a pseudofunctor with braided values

Let `F` be a monoidal pseudofunctor to `Cat` (`CategoryTheory.Pseudofunctor.IsMonoidal`) whose
values are braided monoidal categories and whose functors `F.map f` are braided, such as the modules
over a varying commutative ring with extension of scalars. For a braided monoidal category `C`, the
categories of strong braided monoidal functors `C ⥤ F.obj X` and monoidal natural transformations
form a pseudofunctor `CategoryTheory.Pseudofunctor.braidedFunctor F C`: a morphism `f : X ⟶ Y` acts
by composition with `F.map f`, and the unit and composition isomorphisms are those of `F`. For
modules over a varying ring, its values are the module-valued tensor functors on `C`, with their
base change.

## Main definitions

* `CategoryTheory.Pseudofunctor.braidedFunctor`: the pseudofunctor `X ↦ BraidedFunctor C (F.obj X)`.
* `CategoryTheory.Pseudofunctor.braidedFunctor.val`: an object of a fibre, as a braided functor.
-/

public section

namespace CategoryTheory.Pseudofunctor

open Bicategory MonoidalCategory Functor.LaxMonoidal TauCeti

universe w v v' u u' v₁ u₁

variable {B : Type u} [Bicategory.{w, v} B] (F : B ⥤ᵖ Cat.{v', u'})
  [∀ X, MonoidalCategory (F.obj X)] [∀ X, BraidedCategory (F.obj X)]
  [∀ {X Y : B} (f : X ⟶ Y), (F.map f).toFunctor.Braided] [F.IsMonoidal]
  (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

variable {F C} in
private theorem isMonoidal_whiskerLeft_mapId {X : B} (ω : BraidedFunctor C (F.obj X)) :
    NatTrans.IsMonoidal (F₁ := ω.toFunctor ⋙ (F.map (𝟙 X)).toFunctor) (F₂ := ω.toFunctor)
      (Functor.whiskerLeft ω.toFunctor (F.mapId X).hom.toNatTrans) := by
  have := isMonoidal_mapId_hom (F := F) X
  have h : NatTrans.IsMonoidal (Functor.whiskerLeft ω.toFunctor
      (H := 𝟭 (F.obj X)) (F.mapId X).hom.toNatTrans ≫ ω.toFunctor.rightUnitor.hom) := inferInstance
  -- The component of the right unitor at each object is an identity.
  rwa [show _ ≫ ω.toFunctor.rightUnitor.hom = _ from Category.comp_id _] at h

variable {F C} in
private theorem isMonoidal_whiskerLeft_mapComp {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z)
    (ω : BraidedFunctor C (F.obj X)) :
    NatTrans.IsMonoidal (F₁ := ω.toFunctor ⋙ (F.map (f ≫ g)).toFunctor)
      (F₂ := (ω.toFunctor ⋙ (F.map f).toFunctor) ⋙ (F.map g).toFunctor)
      (Functor.whiskerLeft ω.toFunctor (F.mapComp f g).hom.toNatTrans) := by
  have := isMonoidal_mapComp_hom (F := F) f g
  have h : NatTrans.IsMonoidal (Functor.whiskerLeft ω.toFunctor
      (H := (F.map f).toFunctor ⋙ (F.map g).toFunctor) (F.mapComp f g).hom.toNatTrans ≫
        (Functor.associator ω.toFunctor (F.map f).toFunctor (F.map g).toFunctor).inv) :=
    inferInstance
  -- The component of the associator at each object is an identity.
  rwa [show _ ≫ (Functor.associator ω.toFunctor _ _).inv = _ from Category.comp_id _] at h

/-- Two `2`-morphisms of `Cat` between functors to a category of braided functors are equal if their
components at every object, and there at every `A : C`, are. -/
private theorem hom₂_ext {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D]
    {E : Cat} {G H : E ⟶ Cat.of (BraidedFunctor C D)} {α β : G ⟶ H}
    (h : ∀ (ω : E) (A : C), (α.toNatTrans.app ω).hom.app A = (β.toNatTrans.app ω).hom.app A) :
    α = β := by
  ext ω : 3
  exact BraidedFunctor.hom_ext <| NatTrans.ext <| funext (h ω)

/-- **The pseudofunctor of braided functors into a pseudofunctor.** For a monoidal pseudofunctor `F`
with braided values and braided functors `F.map f`, it sends `X` to the category of strong braided
monoidal functors from `C` to `F.obj X`, and `f` to composition with `F.map f`. -/
-- Exposed because the statements about its fibres use that they are categories of braided functors.
-- The coherence axioms are those of `F` at the values `ω.obj A`: by definition of whiskering and of
-- the unit and composition isomorphisms below, the component at `ω` and `A` of each `2`-morphism is
-- the component at `ω.obj A` of the corresponding `2`-morphism of `F`. `simp` does not close these
-- goals, because it does not identify the category of braided functors with the category bundled in
-- `Cat.of`, and so leaves composites of the components unevaluated. The `IsMonoidal` instances of
-- `mapId` and `mapComp` are given explicitly because the functors underlying the composites
-- `ω.comp _` are those of the two lemmas above by definition only. Private lemmas are used through
-- `by exact`, since an exposed body cannot mention them outside a tactic block.
@[expose, simps obj map]
def braidedFunctor : B ⥤ᵖ Cat where
  obj X := Cat.of (BraidedFunctor C (F.obj X))
  map f := (BraidedFunctor.whiskeringRight C (.of (F.map f).toFunctor)).toCatHom
  map₂ η := NatTrans.toCatHom₂
    { app ω :=
        { hom := Functor.whiskerLeft ω.toFunctor (F.map₂ η).toNatTrans
          isMonoidal := by
            have := IsMonoidal.isMonoidal_map₂ (F := F) η
            exact inferInstanceAs
              (NatTrans.IsMonoidal (Functor.whiskerLeft ω.toFunctor (F.map₂ η).toNatTrans)) }
      naturality ω ω' φ := BraidedFunctor.hom_ext <| NatTrans.ext <| funext fun X ↦
        (F.map₂ η).toNatTrans.naturality (φ.hom.app X) }
  mapId X := Cat.Hom.isoMk <| NatIso.ofComponents
    (fun ω ↦ @BraidedFunctor.isoMk _ _ _ _ _ _ _ _ (ω.comp (.of (F.map (𝟙 X)).toFunctor)) ω
      (Functor.isoWhiskerLeft ω.toFunctor (Cat.Hom.toNatIso (F.mapId X)))
      (by exact isMonoidal_whiskerLeft_mapId ω))
    fun φ ↦ BraidedFunctor.hom_ext <| NatTrans.ext <| funext fun A ↦
      (F.mapId X).hom.toNatTrans.naturality (φ.hom.app A)
  mapComp f g := Cat.Hom.isoMk <| NatIso.ofComponents
    (fun ω ↦ @BraidedFunctor.isoMk _ _ _ _ _ _ _ _ (ω.comp (.of (F.map (f ≫ g)).toFunctor))
      ((ω.comp (.of (F.map f).toFunctor)).comp (.of (F.map g).toFunctor))
      (Functor.isoWhiskerLeft ω.toFunctor (Cat.Hom.toNatIso (F.mapComp f g)))
      (by exact isMonoidal_whiskerLeft_mapComp f g ω))
    fun φ ↦ BraidedFunctor.hom_ext <| NatTrans.ext <| funext fun A ↦
      (F.mapComp f g).hom.toNatTrans.naturality (φ.hom.app A)
  map₂_id f := by
    exact hom₂_ext C fun ω A ↦
      congrArg (fun t ↦ t.toNatTrans.app (ω.obj A)) (F.map₂_id f)
  map₂_comp η θ := by
    exact hom₂_ext C fun ω A ↦
      congrArg (fun t ↦ t.toNatTrans.app (ω.obj A)) (F.map₂_comp η θ)
  map₂_whisker_left f _ _ η := by
    exact hom₂_ext C fun ω A ↦
      congrArg (fun t ↦ t.toNatTrans.app (ω.obj A)) (F.map₂_whisker_left f η)
  map₂_whisker_right η h := by
    exact hom₂_ext C fun ω A ↦
      congrArg (fun t ↦ t.toNatTrans.app (ω.obj A)) (F.map₂_whisker_right η h)
  map₂_associator f g h := by
    exact hom₂_ext C fun ω A ↦
      congrArg (fun t ↦ t.toNatTrans.app (ω.obj A)) (F.map₂_associator f g h)
  map₂_left_unitor f := by
    exact hom₂_ext C fun ω A ↦
      congrArg (fun t ↦ t.toNatTrans.app (ω.obj A)) (F.map₂_left_unitor f)
  map₂_right_unitor f := by
    exact hom₂_ext C fun ω A ↦
      congrArg (fun t ↦ t.toNatTrans.app (ω.obj A)) (F.map₂_right_unitor f)

variable {F C} in
/-- An object of the fibre of `F.braidedFunctor C` over `X`, read as a braided functor. -/
abbrev braidedFunctor.val {X : B} (ω : (F.braidedFunctor C).obj X) : BraidedFunctor C (F.obj X) :=
  ω

section

variable {F C} {X Y Z : B}

/-- Morphisms of a fibre of `F.braidedFunctor C` are composed componentwise. This is
`TauCeti.BraidedFunctor.comp_hom` for the category structure of the fibre, which agrees with that of
`BraidedFunctor C (F.obj X)` only after unfolding `F.braidedFunctor C`. -/
@[reassoc, simp]
theorem braidedFunctor_comp_hom_app {ω₁ ω₂ ω₃ : (F.braidedFunctor C).obj X} (φ : ω₁ ⟶ ω₂)
    (ψ : ω₂ ⟶ ω₃) (A : C) : (φ ≫ ψ).hom.app A = φ.hom.app A ≫ ψ.hom.app A :=
  rfl

/-- The identities of a fibre of `F.braidedFunctor C` are computed componentwise. -/
@[simp]
theorem braidedFunctor_id_hom_app (ω : (F.braidedFunctor C).obj X) (A : C) :
    (BraidedFunctor.Hom.hom (𝟙 ω)).app A = 𝟙 ((braidedFunctor.val ω).obj A) :=
  rfl

/-- Pullback of a morphism in a fibre of `F.braidedFunctor C` is computed componentwise, by pullback
in `F`. -/
-- Not a `simp` lemma, because `simp` rewrites `(F.braidedFunctor C).map f` by `braidedFunctor_map`.
theorem braidedFunctor_map_map_hom_app (f : X ⟶ Y) {ω₁ ω₂ : (F.braidedFunctor C).obj X}
    (φ : ω₁ ⟶ ω₂) (A : C) :
    (((F.braidedFunctor C).map f).toFunctor.map φ).hom.app A =
      (F.map f).toFunctor.map (φ.hom.app A) :=
  rfl

/-- The components of the `2`-morphisms of `F.braidedFunctor C` are those of `F`. -/
@[simp]
theorem braidedFunctor_map₂_app_hom_app {f g : X ⟶ Y} (η : f ⟶ g)
    (ω : (F.braidedFunctor C).obj X) (A : C) :
    (((F.braidedFunctor C).map₂ η).toNatTrans.app ω).hom.app A =
      (F.map₂ η).toNatTrans.app ((braidedFunctor.val ω).obj A) :=
  rfl

/-- The components of the unit isomorphism of `F.braidedFunctor C` are those of `F`. -/
@[simp]
theorem braidedFunctor_mapId_hom_app_hom_app (ω : (F.braidedFunctor C).obj X) (A : C) :
    (((F.braidedFunctor C).mapId X).hom.toNatTrans.app ω).hom.app A =
      (F.mapId X).hom.toNatTrans.app ((braidedFunctor.val ω).obj A) :=
  rfl

/-- The components of the inverse unit isomorphism of `F.braidedFunctor C` are those of `F`. -/
@[simp]
theorem braidedFunctor_mapId_inv_app_hom_app (ω : (F.braidedFunctor C).obj X) (A : C) :
    (((F.braidedFunctor C).mapId X).inv.toNatTrans.app ω).hom.app A =
      (F.mapId X).inv.toNatTrans.app ((braidedFunctor.val ω).obj A) :=
  rfl

/-- The components of the composition isomorphism of `F.braidedFunctor C` are those of `F`. -/
@[simp]
theorem braidedFunctor_mapComp_hom_app_hom_app (f : X ⟶ Y) (g : Y ⟶ Z)
    (ω : (F.braidedFunctor C).obj X) (A : C) :
    (((F.braidedFunctor C).mapComp f g).hom.toNatTrans.app ω).hom.app A =
      (F.mapComp f g).hom.toNatTrans.app ((braidedFunctor.val ω).obj A) :=
  rfl

/-- The components of the inverse composition isomorphism of `F.braidedFunctor C` are those of
`F`. -/
@[simp]
theorem braidedFunctor_mapComp_inv_app_hom_app (f : X ⟶ Y) (g : Y ⟶ Z)
    (ω : (F.braidedFunctor C).obj X) (A : C) :
    (((F.braidedFunctor C).mapComp f g).inv.toNatTrans.app ω).hom.app A =
      (F.mapComp f g).inv.toNatTrans.app ((braidedFunctor.val ω).obj A) :=
  rfl

/-- The components of the comparison `mapComp'` of `F.braidedFunctor C` are those of `F`. -/
@[simp]
theorem braidedFunctor_mapComp'_hom_app_hom_app (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z)
    (h : f ≫ g = fg) (ω : (F.braidedFunctor C).obj X) (A : C) :
    (((F.braidedFunctor C).mapComp' f g fg h).hom.toNatTrans.app ω).hom.app A =
      (F.mapComp' f g fg h).hom.toNatTrans.app ((braidedFunctor.val ω).obj A) := by
  subst h
  rw [mapComp'_eq_mapComp, mapComp'_eq_mapComp]
  exact braidedFunctor_mapComp_hom_app_hom_app f g ω A

/-- The components of the inverse comparison `mapComp'` of `F.braidedFunctor C` are those of
`F`. -/
@[simp]
theorem braidedFunctor_mapComp'_inv_app_hom_app (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z)
    (h : f ≫ g = fg) (ω : (F.braidedFunctor C).obj X) (A : C) :
    (((F.braidedFunctor C).mapComp' f g fg h).inv.toNatTrans.app ω).hom.app A =
      (F.mapComp' f g fg h).inv.toNatTrans.app ((braidedFunctor.val ω).obj A) := by
  subst h
  rw [mapComp'_eq_mapComp, mapComp'_eq_mapComp]
  exact braidedFunctor_mapComp_inv_app_hom_app f g ω A

end

end CategoryTheory.Pseudofunctor
