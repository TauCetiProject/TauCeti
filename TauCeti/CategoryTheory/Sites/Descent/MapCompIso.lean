/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import TauCeti.CategoryTheory.Sites.Descent.DescentData
public import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

/-!
# Descent data in terms of composition isomorphisms

Let `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` be a pseudofunctor and `f i : X i ⟶ S` a family of morphisms.
The transition morphisms of the descent datum of an object `M` over `S`, the pullback of morphisms
between restrictions, and the functor on descent data induced by a strong transformation are all
composites of three kinds of morphisms: restrictions `F(g) φ`, the composition isomorphisms
`(g ≫ u)^* M ≅ g^* u^* M`, and naturality isomorphisms. This file gives these composites in terms of
one isomorphism, `mapCompIso F u g gu h M`, for a morphism `gu` with a proof `h : g ≫ u = gu`.

The components of morphisms to and from the descent datum of `M` are typed as morphisms to and from
`(f i)^* M`, so that they can be composed with other morphisms of the fibre without unfolding
`Pseudofunctor.toDescentData`.

## Main definitions

* `CategoryTheory.Pseudofunctor.mapCompIso`: the isomorphism `(g ≫ u)^* M ≅ g^* u^* M`.
* `CategoryTheory.Pseudofunctor.DescentData.homApp`: the components of a morphism between the
  descent data of two objects over `S`.
* `CategoryTheory.Pseudofunctor.DescentData.objIsoApp`: the components of an isomorphism from the
  descent datum of an object over `S` to a descent datum.
* `CategoryTheory.Pseudofunctor.DescentData.mapObjHom`: for a strong transformation `η`, the
  components of an isomorphism from the image of a descent datum under `η` to the descent datum of
  an object.

## Implementation notes

This file specializes `Pseudofunctor.compIso` to an equality in `C`. Its original type uses the
composition of `Cᵒᵖ` through a different instance path than `Quiver.Hom.toLoc`, and terms which mix
it with `F.map u.op.toLoc` are expensive to check. Giving the comparison a type expressed with
`toLoc` throughout reduces elaboration of the finite projective module API by an order of magnitude.

## References

* Adapted from the W2 drafts in `dadaurs/TauCeti`, file
  `CategoryTheory/Sites/Descent/MapCompIso.lean` of
  `drafts/W2/final/TauCeti` at commit
  `1818de12c886526fc8e7164b51a314b9d85dab2b`.

* [Stacks Project, Tag 026A](https://stacks.math.columbia.edu/tag/026A) for descent data in a
  fibred category.
-/

public section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

universe t v' v u' u

namespace CategoryTheory.Pseudofunctor

open LocallyDiscreteOpToCat

variable {C : Type u} [Category.{v} C] {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}

/-- The isomorphism `(g ≫ u)^* M ≅ g^* u^* M` between the restrictions of an object, for a morphism
`gu` which equals `g ≫ u`. -/
def mapCompIso (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) {X Y Z : C} (u : Y ⟶ X) (g : Z ⟶ Y)
    (gu : Z ⟶ X) (h : g ≫ u = gu) (M : F.obj (.mk (op X))) :
    (F.map gu.op.toLoc).toFunctor.obj M ≅
      (F.map g.op.toLoc).toFunctor.obj ((F.map u.op.toLoc).toFunctor.obj M) :=
  F.compIso u.op g.op gu.op (congrArg Quiver.Hom.op h) M

/-- The comparison `mapCompIso` is `compIso`, for morphisms of `C`. -/
theorem mapCompIso_eq_compIso (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) {X Y Z : C} (u : Y ⟶ X)
    (g : Z ⟶ Y) (gu : Z ⟶ X) (h : g ≫ u = gu) (M : F.obj (.mk (op X))) :
    mapCompIso F u g gu h M = F.compIso u.op g.op gu.op (congrArg Quiver.Hom.op h) M := (rfl)

/-- The forward map of `mapCompIso` is a component of the composition isomorphism of `F`. -/
theorem mapCompIso_hom (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) {X Y Z : C} (u : Y ⟶ X)
    (g : Z ⟶ Y) (gu : Z ⟶ X) (h : g ≫ u = gu) (M : F.obj (.mk (op X))) :
    (mapCompIso F u g gu h M).hom = (F.mapComp' u.op.toLoc g.op.toLoc gu.op.toLoc
      (by rw [← h]; rfl)).hom.toNatTrans.app M := (rfl)

/-- The inverse map of `mapCompIso` is a component of the composition isomorphism of `F`. -/
theorem mapCompIso_inv (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) {X Y Z : C} (u : Y ⟶ X)
    (g : Z ⟶ Y) (gu : Z ⟶ X) (h : g ≫ u = gu) (M : F.obj (.mk (op X))) :
    (mapCompIso F u g gu h M).inv = (F.mapComp' u.op.toLoc g.op.toLoc gu.op.toLoc
      (by rw [← h]; rfl)).inv.toNatTrans.app M := (rfl)

section PullHom

variable {X₁ X₂ Y Z : C} {M₁ : F.obj (.mk (op X₁))} {M₂ : F.obj (.mk (op X₂))}
  {u₁ : Y ⟶ X₁} {u₂ : Y ⟶ X₂}
  (φ : (F.map u₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map u₂.op.toLoc).toFunctor.obj M₂)

/-- The pullback of a morphism between restrictions, in terms of `mapCompIso`. -/
theorem pullHom_eq_mapCompIso (g : Z ⟶ Y) (gu₁ : Z ⟶ X₁) (gu₂ : Z ⟶ X₂) (h₁ : g ≫ u₁ = gu₁)
    (h₂ : g ≫ u₂ = gu₂) :
    pullHom φ g gu₁ gu₂ h₁ h₂ = (mapCompIso F u₁ g gu₁ h₁ M₁).hom ≫
      (F.map g.op.toLoc).toFunctor.map φ ≫ (mapCompIso F u₂ g gu₂ h₂ M₂).inv :=
  (rfl)

/-- The image under a strong transformation of a morphism between restrictions, in terms of the
naturality isomorphisms. -/
theorem mapPullHom_eq_naturalityObjIso (η : F ⟶ G) :
    StrongTrans.mapPullHom η φ = (StrongTrans.naturalityObjIso η u₁.op.toLoc M₁).inv ≫
      (η.app (.mk (op Y))).toFunctor.map φ ≫
        (StrongTrans.naturalityObjIso η u₂.op.toLoc M₂).hom := by
  rw [StrongTrans.mapPullHom_def, StrongTrans.naturalityObjIso_hom,
    StrongTrans.naturalityObjIso_inv]

end PullHom

namespace DescentData

variable {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}

/-- The components of a morphism between the descent data of two objects over `S`. -/
def homApp {M M' : F.obj (.mk (op S))}
    (ψ : (F.toDescentData f).obj M ⟶ (F.toDescentData f).obj M') (i : ι) :
    (F.map (f i).op.toLoc).toFunctor.obj M ⟶ (F.map (f i).op.toLoc).toFunctor.obj M' :=
  ψ.hom i

/-- The components `homApp` are the components of the morphism of descent data. -/
theorem homApp_eq {M M' : F.obj (.mk (op S))}
    (ψ : (F.toDescentData f).obj M ⟶ (F.toDescentData f).obj M') (i : ι) :
    homApp ψ i = ψ.hom i := (rfl)

@[simp]
theorem homApp_id (M : F.obj (.mk (op S))) (i : ι) :
    homApp (𝟙 ((F.toDescentData f).obj M)) i = 𝟙 _ :=
  (homApp_eq _ i).trans (DescentData.id_hom _ i)

@[simp]
theorem homApp_comp {M N P : F.obj (.mk (op S))}
    (φ : (F.toDescentData f).obj M ⟶ (F.toDescentData f).obj N)
    (ψ : (F.toDescentData f).obj N ⟶ (F.toDescentData f).obj P) (i : ι) :
    homApp (φ ≫ ψ) i = homApp φ i ≫ homApp ψ i := by
  simp only [homApp_eq]
  exact DescentData.comp_hom _ _ i

@[simp]
theorem homApp_map {M N : F.obj (.mk (op S))} (φ : M ⟶ N) (i : ι) :
    homApp ((F.toDescentData f).map φ) i = (F.map (f i).op.toLoc).toFunctor.map φ :=
  (homApp_eq _ i).trans (F.toDescentData_map_hom f φ i)

/-- The components `homApp` commute with the transition morphisms. -/
theorem homApp_comm {M M' : F.obj (.mk (op S))}
    (ψ : (F.toDescentData f).obj M ⟶ (F.toDescentData f).obj M') {Y : C} (q : Y ⟶ S) {i j : ι}
    (u : Y ⟶ X i) (v : Y ⟶ X j) (hu : u ≫ f i = q) (hv : v ≫ f j = q) :
    (F.map u.op.toLoc).toFunctor.map (homApp ψ i) ≫
        (mapCompIso F (f i) u q hu M').inv ≫ (mapCompIso F (f j) v q hv M').hom =
      ((mapCompIso F (f i) u q hu M).inv ≫ (mapCompIso F (f j) v q hv M).hom) ≫
        (F.map v.op.toLoc).toFunctor.map (homApp ψ j) :=
  ψ.comm q u v hu hv

/-- A morphism over `S` induces a given morphism of descent data exactly when its restrictions are
the components of the latter. -/
theorem toDescentData_map_eq_iff {M M' : F.obj (.mk (op S))} (φ : M ⟶ M')
    (ψ : (F.toDescentData f).obj M ⟶ (F.toDescentData f).obj M') :
    (F.toDescentData f).map φ = ψ ↔
      ∀ i, (F.map (f i).op.toLoc).toFunctor.map φ = homApp ψ i :=
  ⟨fun h i ↦ congrArg (fun g ↦ g.hom i) h, fun h ↦ DescentData.hom_ext h⟩

variable {D : F.DescentData f}

/-- The components of an isomorphism from the descent datum of an object `M` over `S` to a descent
datum. -/
def objIsoApp {M : F.obj (.mk (op S))} (φ : (F.toDescentData f).obj M ≅ D) (i : ι) :
    (F.map (f i).op.toLoc).toFunctor.obj M ≅ D.obj i :=
  isoApp φ i

/-- The forward map of `objIsoApp` is a component of the forward map. -/
theorem objIsoApp_hom {M : F.obj (.mk (op S))} (φ : (F.toDescentData f).obj M ≅ D) (i : ι) :
    (objIsoApp φ i).hom = φ.hom.hom i := isoApp_hom φ i

/-- The inverse map of `objIsoApp` is a component of the inverse map. -/
theorem objIsoApp_inv {M : F.obj (.mk (op S))} (φ : (F.toDescentData f).obj M ≅ D) (i : ι) :
    (objIsoApp φ i).inv = φ.inv.hom i := isoApp_inv φ i

/-- The components `objIsoApp` commute with the transition morphisms. -/
theorem objIsoApp_comm {M : F.obj (.mk (op S))} (φ : (F.toDescentData f).obj M ≅ D) {Y : C}
    (q : Y ⟶ S) {i j : ι} (u : Y ⟶ X i) (v : Y ⟶ X j) (hu : u ≫ f i = q) (hv : v ≫ f j = q) :
    (F.map u.op.toLoc).toFunctor.map (objIsoApp φ i).hom ≫ D.hom q u v hu hv =
      ((mapCompIso F (f i) u q hu M).inv ≫ (mapCompIso F (f j) v q hv M).hom) ≫
        (F.map v.op.toLoc).toFunctor.map (objIsoApp φ j).hom :=
  isoApp_hom_comm φ q u v hu hv

/-- Isomorphisms `(f i)^* M ≅ D.obj i` which are compatible with the transition morphisms of `D`
form an isomorphism from the descent datum of `M` to `D`. -/
def objIsoMk {M : F.obj (.mk (op S))} (φ : ∀ i, (F.map (f i).op.toLoc).toFunctor.obj M ≅ D.obj i)
    (h : ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (hu : u ≫ f i = q)
      (hv : v ≫ f j = q), (F.map u.op.toLoc).toFunctor.map (φ i).hom ≫ D.hom q u v hu hv =
        ((mapCompIso F (f i) u q hu M).inv ≫ (mapCompIso F (f j) v q hv M).hom) ≫
          (F.map v.op.toLoc).toFunctor.map (φ j).hom) : (F.toDescentData f).obj M ≅ D :=
  DescentData.isoMk φ h

@[simp]
theorem objIsoApp_objIsoMk {M : F.obj (.mk (op S))}
    (φ : ∀ i, (F.map (f i).op.toLoc).toFunctor.obj M ≅ D.obj i)
    (h : ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (hu : u ≫ f i = q)
      (hv : v ≫ f j = q), (F.map u.op.toLoc).toFunctor.map (φ i).hom ≫ D.hom q u v hu hv =
        ((mapCompIso F (f i) u q hu M).inv ≫ (mapCompIso F (f j) v q hv M).hom) ≫
          (F.map v.op.toLoc).toFunctor.map (φ j).hom) (i : ι) :
    objIsoApp (objIsoMk φ h) i = φ i :=
  isoApp_isoMk (D₁ := (F.toDescentData f).obj M) (D₂ := D) φ h i

section StrongTrans

variable (η : F ⟶ G) {N : G.obj (.mk (op S))}
  (e : (G.toDescentData f).obj N ≅ (η.mapDescentData f).obj D)

/-- For a strong transformation `η : F ⟶ G` and a descent datum `D` for `F`, the components of an
isomorphism from `η D` to the descent datum of an object `N` over `S`. -/
def mapObjHom (i : ι) : (η.app (.mk (op (X i)))).toFunctor.obj (D.obj i) ⟶
    (G.map (f i).op.toLoc).toFunctor.obj N :=
  e.inv.hom i

/-- The morphisms `mapObjHom` are the components of the inverse map. -/
theorem mapObjHom_eq (i : ι) : mapObjHom η e i = e.inv.hom i := (rfl)

instance (i : ι) : IsIso (mapObjHom η e i) :=
  by rw [mapObjHom_eq, ← isoApp_inv]; exact (isoApp e i).isIso_inv

/-- The morphisms `mapObjHom` commute with the transition morphisms. -/
theorem mapObjHom_comm {Y : C} (q : Y ⟶ S) {i j : ι} (u : Y ⟶ X i) (v : Y ⟶ X j)
    (hu : u ≫ f i = q) (hv : v ≫ f j = q) :
    (G.map u.op.toLoc).toFunctor.map (mapObjHom η e i) ≫
        (mapCompIso G (f i) u q hu N).inv ≫ (mapCompIso G (f j) v q hv N).hom =
      StrongTrans.mapPullHom η (D.hom q u v hu hv) ≫
        (G.map v.op.toLoc).toFunctor.map (mapObjHom η e j) :=
  e.inv.comm q u v hu hv

end StrongTrans

end DescentData

end CategoryTheory.Pseudofunctor
