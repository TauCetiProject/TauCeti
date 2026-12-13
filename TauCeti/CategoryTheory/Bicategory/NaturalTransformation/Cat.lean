/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Aut.Conjugation
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Equivalence
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import TauCeti.CategoryTheory.Category.Cat
public import TauCeti.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Equivalence

/-!
# Strong transformations into `Cat` and pointwise equivalences

A strong transformation between pseudofunctors into `Cat` that take the same values on objects
can have identity components. Its naturality isomorphism at `f` is then determined by a natural
isomorphism `e : T ≅ U` between the two functors `T` and `U` that the pseudofunctors assign to
`f`, as the composite `ρ_ T ≪≫ e ≪≫ (λ_ U).symm : T ≫ 𝟙 _ ≅ 𝟙 _ ≫ U`.

This file reduces the conditions on such data to componentwise identities between the natural
isomorphisms `e`: the unit and composition conditions
(`Cat.rightUnitor_trans_leftUnitor_symm_naturality_id`,
`Cat.rightUnitor_trans_leftUnitor_symm_naturality_comp`), and the condition on an invertible
modification with unitor components from a composite of two such transformations to the identity
(`Cat.rightUnitor_trans_leftUnitor_symm_comp_modification`). The statements quantify over
arbitrary `1`-morphisms, so that they apply by unification to goals whose `1`-morphisms are values
of composite pseudofunctors, which `simp` and `rw` do not see through. The same reduction
handles identity and composite transport cells. The file also evaluates the naturality cell
of a composite strong transformation on objects, with the Cat endpoints made explicit, and
packages the components of a naturality isomorphism at an object
(`Pseudofunctor.StrongTrans.naturalityObjIso`), with their naturality and their composition
law along a composite (`Pseudofunctor.StrongTrans.naturalityObjIso_hom_comp'`), and the naturality
square of a modification on objects
(`Pseudofunctor.StrongTrans.app_comp_naturalityObjIso_hom`). On objects, it also evaluates the
naturality cells of identity transformations (`Pseudofunctor.StrongTrans.id_naturality_hom_app`)
and the unit condition of a strong transformation at a `1`-morphism equal to an identity
(`Pseudofunctor.StrongTrans.naturality_id'_hom_app_comp_mapId'_hom_app`). It also shows stability
of essential images under the target functors (`Pseudofunctor.StrongTrans.map_obj_mem_essImage`),
conjugates pullbacks of morphisms by the naturality isomorphisms of a strong transformation,
and computes the image of a morphism between pullbacks along an identity transported back along
`mapId'` (`Pseudofunctor.StrongTrans.map_mapId'_inv_comp_comp_mapId'_hom`). It also provides
`Pseudofunctor.StrongTrans.mkOfEq`, constructing a strong transformation between `Cat`-valued
pseudofunctors out of a locally discrete bicategory from object-level equalities. When the values of
the target pseudofunctor are groupoids, every modification between strong transformations into it
is invertible (`Pseudofunctor.StrongTrans.isGroupoid_of_isGroupoid`). An invertible modification
into a discrete-valued pseudofunctor gives equality (`StrongTrans.eq_of_iso_of_isDiscrete`).

A strong transformation into `Cat` is an equivalence whenever its component functors are
equivalences, for an arbitrary source bicategory. Specializing `StrongTrans.equivalenceMk` to
the chosen component quasi-inverses, units, and counits gives
`StrongTrans.equivalenceOfIsEquivalence`. Its inverse naturality satisfies compatibility with
those counits; the component equations allow callers to use the equivalence without unfolding
its construction. Conversely, the components of an equivalence in the bicategory of
pseudofunctors into `Cat` form equivalences of categories (`Bicategory.Equivalence.appEquivalence`),
so its component functors and those of its inverse are equivalences of categories
(`Bicategory.Equivalence.isEquivalence_hom_app`, `Bicategory.Equivalence.isEquivalence_inv_app`).
-/

public section

universe w v

namespace CategoryTheory

open Bicategory

namespace Cat

/-- The components of the isomorphism `ρ_ T ≪≫ e ≪≫ (λ_ U).symm : T ≫ 𝟙 _ ≅ 𝟙 _ ≫ U` are those
of `e`. -/
lemma rightUnitor_trans_leftUnitor_symm_hom_app {D D' : Cat.{v, w}} {T U : D ⟶ D'} (e : T ≅ U)
    (X : D) :
    (ρ_ T ≪≫ e ≪≫ (λ_ U).symm).hom.toNatTrans.app X = e.hom.toNatTrans.app X := by
  simp

/-- The components of the inverse of `ρ_ T ≪≫ e ≪≫ (λ_ U).symm : T ≫ 𝟙 _ ≅ 𝟙 _ ≫ U` are those
of the inverse of `e`. -/
lemma rightUnitor_trans_leftUnitor_symm_inv_app {D D' : Cat.{v, w}} {T U : D ⟶ D'} (e : T ≅ U)
    (X : D) :
    (ρ_ T ≪≫ e ≪≫ (λ_ U).symm).inv.toNatTrans.app X = e.inv.toNatTrans.app X := by
  simp

/-- The unit condition for a strong transformation with identity component and naturality
isomorphism `ρ_ T ≪≫ e ≪≫ (λ_ U).symm`, reduced to a componentwise identity. -/
lemma rightUnitor_trans_leftUnitor_symm_naturality_id {D : Cat.{v, w}} {T U : D ⟶ D} (e : T ≅ U)
    (mT : T ≅ 𝟙 D) (mU : U ≅ 𝟙 D)
    (h : ∀ X, e.hom.toNatTrans.app X ≫ mU.hom.toNatTrans.app X = mT.hom.toNatTrans.app X) :
    (ρ_ T ≪≫ e ≪≫ (λ_ U).symm).hom ≫ 𝟙 D ◁ mU.hom =
      mT.hom ▷ 𝟙 D ≫ (λ_ (𝟙 D)).hom ≫ (ρ_ (𝟙 D)).inv := by
  ext X
  simpa using h X

/-- The composition condition for a strong transformation with identity components and
naturality isomorphisms `ρ_ T ≪≫ e ≪≫ (λ_ U).symm`, reduced to a componentwise identity. -/
lemma rightUnitor_trans_leftUnitor_symm_naturality_comp {D₀ D₁ D₂ : Cat.{v, w}}
    {T₀₁ U₀₁ : D₀ ⟶ D₁} {T₁₂ U₁₂ : D₁ ⟶ D₂} {T₀₂ U₀₂ : D₀ ⟶ D₂} (e₀₁ : T₀₁ ≅ U₀₁)
    (e₁₂ : T₁₂ ≅ U₁₂) (e₀₂ : T₀₂ ≅ U₀₂) (mT : T₀₂ ≅ T₀₁ ≫ T₁₂) (mU : U₀₂ ≅ U₀₁ ≫ U₁₂)
    (h : ∀ X, e₀₂.hom.toNatTrans.app X ≫ mU.hom.toNatTrans.app X =
      mT.hom.toNatTrans.app X ≫ e₁₂.hom.toNatTrans.app (T₀₁.toFunctor.obj X) ≫
        U₁₂.toFunctor.map (e₀₁.hom.toNatTrans.app X)) :
    (ρ_ T₀₂ ≪≫ e₀₂ ≪≫ (λ_ U₀₂).symm).hom ≫ 𝟙 D₀ ◁ mU.hom =
      mT.hom ▷ 𝟙 D₂ ≫ (α_ _ _ _).hom ≫ T₀₁ ◁ (ρ_ T₁₂ ≪≫ e₁₂ ≪≫ (λ_ U₁₂).symm).hom ≫
        (α_ _ _ _).inv ≫ (ρ_ T₀₁ ≪≫ e₀₁ ≪≫ (λ_ U₀₁).symm).hom ▷ U₁₂ ≫ (α_ _ _ _).hom := by
  ext X
  simpa using h X

/-- The modification condition for an invertible modification with left unitor components from
the composite of two strong transformations into `Cat` with identity components to the identity,
when their naturality isomorphisms are given by mutually inverse isomorphisms `e` and `e'`. -/
lemma rightUnitor_trans_leftUnitor_symm_comp_modification {D D' : Cat.{v, w}} {T U : D ⟶ D'}
    (e : T ≅ U) (e' : U ≅ T)
    (h : ∀ X, e.hom.toNatTrans.app X ≫ e'.hom.toNatTrans.app X = 𝟙 _) :
    T ◁ (λ_ (𝟙 D')).hom ≫ (ρ_ T ≪≫ (λ_ T).symm).hom =
      ((α_ _ _ _).inv ≫ (ρ_ T ≪≫ e ≪≫ (λ_ U).symm).hom ▷ 𝟙 D' ≫ (α_ _ _ _).hom ≫
        𝟙 D ◁ (ρ_ U ≪≫ e' ≪≫ (λ_ T).symm).hom ≫ (α_ _ _ _).inv) ≫ (λ_ (𝟙 D)).hom ▷ T := by
  ext X
  simpa using (h X).symm

/-- The identity transport cell gives a modification with identity components. -/
lemma rightUnitor_trans_leftUnitor_symm_id_modification {D D' : Cat.{v, w}}
    {T : D ⟶ D'} (e : T ≅ T) (h : ∀ X, e.hom.toNatTrans.app X = 𝟙 _) :
    T ◁ 𝟙 (𝟙 D') ≫ ((ρ_ T).hom ≫ (λ_ T).inv) =
      (ρ_ T ≪≫ e ≪≫ (λ_ T).symm).hom ≫ 𝟙 (𝟙 D) ▷ T := by
  ext X
  simpa using (h X).symm

/-- Composition of transport cells gives a modification with inverse left unitor
components. The component equation records the composite of the two natural isomorphisms. -/
lemma rightUnitor_trans_leftUnitor_symm_trans_modification {D D' : Cat.{v, w}}
    {T U V : D ⟶ D'} (e : T ≅ U) (e' : U ≅ V) (e'' : T ≅ V)
    (h : ∀ X, e.hom.toNatTrans.app X ≫ e'.hom.toNatTrans.app X = e''.hom.toNatTrans.app X) :
    T ◁ (λ_ (𝟙 D')).inv ≫
        ((α_ T (𝟙 D') (𝟙 D')).inv ≫
          (ρ_ T ≪≫ e ≪≫ (λ_ U).symm).hom ▷ 𝟙 D' ≫
          (α_ (𝟙 D) U (𝟙 D')).hom ≫
          𝟙 D ◁ (ρ_ U ≪≫ e' ≪≫ (λ_ V).symm).hom ≫
          (α_ (𝟙 D) (𝟙 D) V).inv) =
      (ρ_ T ≪≫ e'' ≪≫ (λ_ V).symm).hom ≫ (λ_ (𝟙 D)).inv ▷ V := by
  ext X
  simpa using h X

end Cat

namespace Pseudofunctor.StrongTrans

universe w₁ v₁ u₁

/-- The naturality cell of a composite strong transformation into `Cat`, on objects. -/
lemma comp_naturality_hom_app {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G H : B ⥤ᵖ Cat.{v, w}} (η : F ⟶ G) (θ : G ⟶ H)
    {a b : B} (f : a ⟶ b) (X : F.obj a) :
    ((η ≫ θ).naturality f).hom.toNatTrans.app X =
      (θ.app b).toFunctor.map ((η.naturality f).hom.toNatTrans.app X) ≫
        (θ.naturality f).hom.toNatTrans.app ((η.app a).toFunctor.obj X) := by
  -- Fix the functor endpoints before simplifying the bicategorical component formula.
  let T : F.obj a ⟶ F.obj b := F.map f
  let U : G.obj a ⟶ G.obj b := G.map f
  let V : H.obj a ⟶ H.obj b := H.map f
  let ηa : F.obj a ⟶ G.obj a := η.app a
  let ηb : F.obj b ⟶ G.obj b := η.app b
  let θa : G.obj a ⟶ H.obj a := θ.app a
  let θb : G.obj b ⟶ H.obj b := θ.app b
  let m : T ≫ ηb ⟶ ηa ≫ U := (η.naturality f).hom
  let n : U ≫ θb ⟶ θa ≫ V := (θ.naturality f).hom
  have h : ((α_ T ηb θb).inv ≫ m ▷ θb ≫ (α_ ηa U θb).hom ≫
        ηa ◁ n ≫ (α_ ηa θa V).inv).toNatTrans.app X =
      θb.toFunctor.map (m.toNatTrans.app X) ≫ n.toNatTrans.app (ηa.toFunctor.obj X) := by
    simp
  exact (congrArg (fun m => m.toNatTrans.app X)
    (categoryStruct_comp_naturality_hom η θ f)).trans h

/-- The naturality cell of the identity strong transformation of a pseudofunctor into `Cat` has
identity components. `simp` proves this, but the form here can be used by `rw` in hypotheses
whose other terms are typed by the components of the identity transformation. -/
lemma id_naturality_hom_app {B : Type u₁} [Bicategory.{w₁, v₁} B] {F : B ⥤ᵖ Cat.{v, w}}
    {a b : B} (f : a ⟶ b) (X : F.obj a) :
    ((𝟙 F : F ⟶ F).naturality f).hom.toNatTrans.app X = 𝟙 _ :=
  -- The naturality cell is `ρ_ (F.map f) ≪≫ (λ_ (F.map f)).symm`, whose components are
  -- identities of `Cat`.
  Category.comp_id (𝟙 ((F.map f).toFunctor.obj X))

/-- The unit condition of a strong transformation into `Cat` on objects, for a `1`-morphism `f`
equal to an identity: the naturality cell at `f` followed by the unit comparison of the target
is the image of the unit comparison of the source. -/
@[reassoc]
lemma naturality_id'_hom_app_comp_mapId'_hom_app {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G : B ⥤ᵖ Cat.{v, w}} (η : F ⟶ G) {a : B} (f : a ⟶ a) (hf : f = 𝟙 a) (X : F.obj a) :
    (η.naturality f).hom.toNatTrans.app X ≫
        (G.mapId' f hf).hom.toNatTrans.app ((η.app a).toFunctor.obj X) =
      (η.app a).toFunctor.map ((F.mapId' f hf).hom.toNatTrans.app X) := by
  subst hf
  simp [mapId'_eq_mapId, naturality_id_hom_app]

/-- The inverse naturality cell of a composite strong transformation into `Cat`, on objects. -/
lemma comp_naturality_inv_app {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G H : B ⥤ᵖ Cat.{v, w}} (η : F ⟶ G) (θ : G ⟶ H)
    {a b : B} (f : a ⟶ b) (X : F.obj a) :
    ((η ≫ θ).naturality f).inv.toNatTrans.app X =
      (θ.naturality f).inv.toNatTrans.app ((η.app a).toFunctor.obj X) ≫
        (θ.app b).toFunctor.map ((η.naturality f).inv.toNatTrans.app X) := by
  -- As in `comp_naturality_hom_app`, fix the functor endpoints first.
  let T : F.obj a ⟶ F.obj b := F.map f
  let V : H.obj a ⟶ H.obj b := H.map f
  let U : G.obj a ⟶ G.obj b := G.map f
  let ηa : F.obj a ⟶ G.obj a := η.app a
  let ηb : F.obj b ⟶ G.obj b := η.app b
  let θa : G.obj a ⟶ H.obj a := θ.app a
  let θb : G.obj b ⟶ H.obj b := θ.app b
  let m : ηa ≫ U ⟶ T ≫ ηb := (η.naturality f).inv
  let n : θa ≫ V ⟶ U ≫ θb := (θ.naturality f).inv
  have h : ((α_ ηa θa V).hom ≫ ηa ◁ n ≫ (α_ ηa U θb).inv ≫
        m ▷ θb ≫ (α_ T ηb θb).hom).toNatTrans.app X =
      n.toNatTrans.app (ηa.toFunctor.obj X) ≫ θb.toFunctor.map (m.toNatTrans.app X) := by
    simp
  exact (congrArg (fun m => m.toNatTrans.app X)
    (categoryStruct_comp_naturality_inv η θ f)).trans h

/-- The component at an object `X` of the naturality isomorphism of a strong transformation
`η : F ⟶ G` into `Cat` along `f : a ⟶ b`: the image under `η` of the transport of `X` along `f`
is isomorphic to the transport along `f` of the image of `X` under `η`. -/
noncomputable def naturalityObjIso {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G : B ⥤ᵖ Cat.{v, w}} (η : StrongTrans F G) {a b : B} (f : a ⟶ b) (X : F.obj a) :
    (η.app b).toFunctor.obj ((F.map f).toFunctor.obj X) ≅
      (G.map f).toFunctor.obj ((η.app a).toFunctor.obj X) :=
  (Cat.Hom.toNatIso (η.naturality f)).app X

@[simp]
lemma naturalityObjIso_hom {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G : B ⥤ᵖ Cat.{v, w}} (η : StrongTrans F G) {a b : B} (f : a ⟶ b) (X : F.obj a) :
    (η.naturalityObjIso f X).hom = (η.naturality f).hom.toNatTrans.app X :=
  (rfl)

@[simp]
lemma naturalityObjIso_inv {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G : B ⥤ᵖ Cat.{v, w}} (η : StrongTrans F G) {a b : B} (f : a ⟶ b) (X : F.obj a) :
    (η.naturalityObjIso f X).inv = (η.naturality f).inv.toNatTrans.app X :=
  (rfl)

/-- The naturality isomorphism conjugates the two ways of mapping an automorphism along a
strong transformation and a base morphism. -/
lemma mapAut_naturality {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G : B ⥤ᵖ Cat.{v, w}} (η : StrongTrans F G) {a b : B} (f : a ⟶ b)
    (X : F.obj a) (t : Aut X) :
    (G.map f).toFunctor.mapAut _ ((η.app a).toFunctor.mapAut X t) =
      Aut.autMulEquivOfIso (η.naturalityObjIso f X)
        ((η.app b).toFunctor.mapAut _ ((F.map f).toFunctor.mapAut X t)) := by
  simpa only [naturalityObjIso, Cat.Hom.comp_toFunctor, Functor.comp_mapAut] using
    Functor.mapAut_eq_autMulEquivOfIso_app (Cat.Hom.toNatIso (η.naturality f)) X t

/-- The component of a composite strong transformation maps automorphisms by successively
applying the component functors. -/
lemma comp_app_mapAut {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G H : B ⥤ᵖ Cat.{v, w}} (η : F ⟶ G) (θ : G ⟶ H) (a : B)
    (X : F.obj a) (t : Aut X) :
    ((η ≫ θ).app a).toFunctor.mapAut X t =
      (θ.app a).toFunctor.mapAut _ ((η.app a).toFunctor.mapAut X t) := by
  simp only [comp_app, Cat.Hom.comp_toFunctor]
  exact Functor.comp_mapAut _ _ _ _

/-- The essential image of a strong transformation into `Cat` is stable under its target's
functors on `1`-morphisms. -/
lemma map_obj_mem_essImage {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G : B ⥤ᵖ Cat.{v, w}} (η : StrongTrans F G) {a b : B} (f : a ⟶ b) {X : G.obj a}
    (hX : (η.app a).toFunctor.essImage X) :
    (η.app b).toFunctor.essImage ((G.map f).toFunctor.obj X) :=
  ⟨(F.map f).toFunctor.obj hX.witness,
    ⟨η.naturalityObjIso f _ ≪≫ (G.map f).toFunctor.mapIso hX.getIso⟩⟩

/-- The naturality isomorphism of a strong transformation `η : F ⟶ G` into `Cat` along a
composite `f ≫ g = fg`, on an object `X`: it is the image under `η` of the composition isomorphism
of `F`, followed by the naturality isomorphisms along `g` and along `f`, and the inverse of the
composition isomorphism of `G`. -/
lemma naturalityObjIso_hom_comp' {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G : B ⥤ᵖ Cat.{v, w}} (η : StrongTrans F G) {a b c : B} (f : a ⟶ b) (g : b ⟶ c)
    (fg : a ⟶ c) (h : f ≫ g = fg) (X : F.obj a) :
    (η.naturalityObjIso fg X).hom =
      (η.app c).toFunctor.map ((F.mapComp' f g fg h).hom.toNatTrans.app X) ≫
        (η.naturalityObjIso g ((F.map f).toFunctor.obj X)).hom ≫
          (G.map g).toFunctor.map (η.naturalityObjIso f X).hom ≫
            (G.mapComp' f g fg h).inv.toNatTrans.app ((η.app a).toFunctor.obj X) := by
  subst h
  rw [mapComp'_eq_mapComp, mapComp'_eq_mapComp, naturalityObjIso_hom,
    naturality_comp_hom_app]
  simp

/-- Naturality of the components of the naturality isomorphism of a strong transformation into
`Cat`. -/
@[reassoc]
lemma naturalityObjIso_hom_naturality {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G : B ⥤ᵖ Cat.{v, w}} (η : StrongTrans F G) {a b : B} (f : a ⟶ b) {X Y : F.obj a}
    (φ : X ⟶ Y) :
    (η.app b).toFunctor.map ((F.map f).toFunctor.map φ) ≫ (η.naturalityObjIso f Y).hom =
      (η.naturalityObjIso f X).hom ≫ (G.map f).toFunctor.map ((η.app a).toFunctor.map φ) :=
  by simpa using (η.naturality f).hom.toNatTrans.naturality φ

/-- Naturality of the inverses of the components of the naturality isomorphism of a strong
transformation into `Cat`. -/
@[reassoc]
lemma naturalityObjIso_inv_naturality {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G : B ⥤ᵖ Cat.{v, w}} (η : StrongTrans F G) {a b : B} (f : a ⟶ b) {X Y : F.obj a}
    (φ : X ⟶ Y) :
    (G.map f).toFunctor.map ((η.app a).toFunctor.map φ) ≫ (η.naturalityObjIso f Y).inv =
      (η.naturalityObjIso f X).inv ≫ (η.app b).toFunctor.map ((F.map f).toFunctor.map φ) := by
  rw [Iso.comp_inv_eq, Category.assoc, naturalityObjIso_hom_naturality, Iso.inv_hom_id_assoc]

/-- The naturality square of a modification `Δ : η ⟶ θ` between strong transformations into
`Cat` along `f`, on an object, written with the naturality isomorphisms of `η` and `θ`. -/
@[reassoc]
lemma app_comp_naturalityObjIso_hom {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G : B ⥤ᵖ Cat.{v, w}} {η θ : F ⟶ G} (Δ : η ⟶ θ) {a b : B} (f : a ⟶ b) (X : F.obj a) :
    (Δ.as.app b).toNatTrans.app ((F.map f).toFunctor.obj X) ≫ (θ.naturalityObjIso f X).hom =
      (η.naturalityObjIso f X).hom ≫ (G.map f).toFunctor.map ((Δ.as.app a).toNatTrans.app X) := by
  have h := congrArg (fun t ↦ t.toNatTrans.app X) (Δ.as.naturality f)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at h
  rw [naturalityObjIso_hom, naturalityObjIso_hom]
  -- `h` matches the goal after unfolding the composite functors in `Cat`.
  exact h

/-- Conjugating by the naturality isomorphism of a strong transformation `η` into `Cat` at `f`
turns the image under `η.app b` of the pullback of a morphism `φ` into the pullback of the image
of `φ` under `η.app a`. -/
@[reassoc]
lemma naturality_naturality_1 {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G : B ⥤ᵖ Cat.{v, w}} (η : F ⟶ G) {a b : B} (f : a ⟶ b) {X Y : F.obj a} (φ : X ⟶ Y) :
    (η.naturality f).inv.toNatTrans.app X ≫
        (η.app b).toFunctor.map ((F.map f).toFunctor.map φ) ≫
          (η.naturality f).hom.toNatTrans.app Y =
      (G.map f).toFunctor.map ((η.app a).toFunctor.map φ) :=
  NatIso.naturality_1 (Cat.Hom.toNatIso (η.naturality f)) φ

/-- For a `1`-morphism `f` equal to an identity, the image under a strong transformation `η` into
`Cat` of a morphism `φ` between pullbacks along `f`, transported back along `F.mapId' f`, is the
image of `φ` conjugated by the naturality isomorphism of `η` at `f` and by `G.mapId' f`. -/
lemma map_mapId'_inv_comp_comp_mapId'_hom {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G : B ⥤ᵖ Cat.{v, w}} (η : F ⟶ G) {a : B} (f : a ⟶ a) (hf : f = 𝟙 a) {X Y : F.obj a}
    (φ : (F.map f).toFunctor.obj X ⟶ (F.map f).toFunctor.obj Y) :
    (η.app a).toFunctor.map ((F.mapId' f hf).inv.toNatTrans.app X ≫ φ ≫
        (F.mapId' f hf).hom.toNatTrans.app Y) =
      (G.mapId' f hf).inv.toNatTrans.app ((η.app a).toFunctor.obj X) ≫
        (η.naturality f).inv.toNatTrans.app X ≫ (η.app a).toFunctor.map φ ≫
          (η.naturality f).hom.toNatTrans.app Y ≫
            (G.mapId' f hf).hom.toNatTrans.app ((η.app a).toFunctor.obj Y) := by
  subst hf
  simp [mapId'_eq_mapId, naturality_id_inv_app, naturality_id_hom_app]

/-- If the values of `G` are groupoids, every modification between strong transformations
`F ⟶ G` is invertible, so strong transformations `F ⟶ G` and their modifications form a
groupoid. This applies when `G` is a gerbe. -/
instance isGroupoid_of_isGroupoid {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G : B ⥤ᵖ Cat.{v, w}} [∀ b, IsGroupoid (G.obj b)] : IsGroupoid (F ⟶ G) where
  all_isIso Γ := by
    have (a : B) : IsIso (Γ.as.app a) := Cat.Hom₂.isIso_of_isIso_app _
    exact isIso_of_isIso_app Γ

/-- An invertible modification into a discrete-valued pseudofunctor is an equality. -/
theorem eq_of_iso_of_isDiscrete {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {P Q : B ⥤ᵖ Cat.{v, w}} [∀ T, IsDiscrete (Q.obj T)]
    {f g : P ⟶ Q} (e : f ≅ g) : f = g := by
  have happ : f.app = g.app := by
    funext T
    apply Cat.Hom.ext
    exact CategoryTheory.Functor.ext
      (fun x ↦ IsDiscrete.eq_of_hom ((e.hom.as.app T).toNatTrans.app x))
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  -- After identifying the component functors, the naturality constraints are unique.
  cases f
  cases g
  cases happ
  congr
  funext T U h
  apply Iso.ext
  apply Cat.Hom₂.ext
  ext
  apply Subsingleton.elim

/-- Construct a strong transformation between `Cat`-valued pseudofunctors out of a locally discrete
bicategory when the naturality squares commute strictly on objects. -/
-- Exposed so `(mkOfEq ...).app R` reduces to `app R`, which is needed to typecheck
-- `mkOfEq_naturality` and its componentwise `eqToHom` formulas.
@[expose]
def mkOfEq {B : Type u₁} [Bicategory.{w₁, v₁} B] [IsLocallyDiscrete B]
    {F G : B ⥤ᵖ Cat.{v, w}}
    (app : ∀ R : B, F.obj R ⟶ G.obj R)
    (hobj : ∀ {R S : B} (f : R ⟶ S) (X : F.obj R),
      (app S).toFunctor.obj ((F.map f).toFunctor.obj X) =
        (G.map f).toFunctor.obj ((app R).toFunctor.obj X))
    (hmap : ∀ {R S : B} (f : R ⟶ S) {X Y : F.obj R} (α : X ⟶ Y),
      (app S).toFunctor.map ((F.map f).toFunctor.map α) ≫ eqToHom (hobj f Y) =
        eqToHom (hobj f X) ≫ (G.map f).toFunctor.map ((app R).toFunctor.map α))
    (hid : ∀ (R : B) (X : F.obj R),
      eqToHom (hobj (𝟙 R) X) ≫ (G.mapId R).hom.toNatTrans.app ((app R).toFunctor.obj X) =
        (app R).toFunctor.map ((F.mapId R).hom.toNatTrans.app X))
    (hcomp : ∀ {R S T : B} (f : R ⟶ S) (g : S ⟶ T) (X : F.obj R),
      eqToHom (hobj (f ≫ g) X) ≫ (G.mapComp f g).hom.toNatTrans.app ((app R).toFunctor.obj X) =
        (app T).toFunctor.map ((F.mapComp f g).hom.toNatTrans.app X) ≫
          eqToHom (hobj g ((F.map f).toFunctor.obj X)) ≫
          (G.map g).toFunctor.map (eqToHom (hobj f X))) :
    F ⟶ G where
  app := app
  naturality {R S} f :=
    Cat.Hom.isoMk (NatIso.ofComponents (fun X => eqToIso (hobj f X)) (fun α => hmap f α))
  naturality_naturality {R S f g} η :=
    Pseudofunctor.naturality_naturality_of_locallyDiscrete F G app
      (fun f => Cat.Hom.isoMk (NatIso.ofComponents (fun X => eqToIso (hobj f X))
        (fun α => hmap f α))) η
  naturality_id R :=
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_leftUnitor_hom_comp_rightUnitor_inv _ _ _
      (fun X => by
        rw [Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans]
        exact hid R X)
  naturality_comp {R S T} f g :=
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_associators _ _ _ _ _
      (fun X => by
        rw [Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans]
        exact hcomp f g X)

@[simp]
lemma mkOfEq_app {B : Type u₁} [Bicategory.{w₁, v₁} B] [IsLocallyDiscrete B]
    {F G : B ⥤ᵖ Cat.{v, w}}
    (app : ∀ R : B, F.obj R ⟶ G.obj R)
    (hobj : ∀ {R S : B} (f : R ⟶ S) (X : F.obj R),
      (app S).toFunctor.obj ((F.map f).toFunctor.obj X) =
        (G.map f).toFunctor.obj ((app R).toFunctor.obj X))
    (hmap : ∀ {R S : B} (f : R ⟶ S) {X Y : F.obj R} (α : X ⟶ Y),
      (app S).toFunctor.map ((F.map f).toFunctor.map α) ≫ eqToHom (hobj f Y) =
        eqToHom (hobj f X) ≫ (G.map f).toFunctor.map ((app R).toFunctor.map α))
    (hid : ∀ (R : B) (X : F.obj R),
      eqToHom (hobj (𝟙 R) X) ≫ (G.mapId R).hom.toNatTrans.app ((app R).toFunctor.obj X) =
        (app R).toFunctor.map ((F.mapId R).hom.toNatTrans.app X))
    (hcomp : ∀ {R S T : B} (f : R ⟶ S) (g : S ⟶ T) (X : F.obj R),
      eqToHom (hobj (f ≫ g) X) ≫ (G.mapComp f g).hom.toNatTrans.app ((app R).toFunctor.obj X) =
        (app T).toFunctor.map ((F.mapComp f g).hom.toNatTrans.app X) ≫
          eqToHom (hobj g ((F.map f).toFunctor.obj X)) ≫
          (G.map g).toFunctor.map (eqToHom (hobj f X)))
    (R : B) :
    (mkOfEq app hobj hmap hid hcomp).app R = app R := (rfl)

@[simp]
lemma mkOfEq_naturality {B : Type u₁} [Bicategory.{w₁, v₁} B] [IsLocallyDiscrete B]
    {F G : B ⥤ᵖ Cat.{v, w}}
    (app : ∀ R : B, F.obj R ⟶ G.obj R)
    (hobj : ∀ {R S : B} (f : R ⟶ S) (X : F.obj R),
      (app S).toFunctor.obj ((F.map f).toFunctor.obj X) =
        (G.map f).toFunctor.obj ((app R).toFunctor.obj X))
    (hmap : ∀ {R S : B} (f : R ⟶ S) {X Y : F.obj R} (α : X ⟶ Y),
      (app S).toFunctor.map ((F.map f).toFunctor.map α) ≫ eqToHom (hobj f Y) =
        eqToHom (hobj f X) ≫ (G.map f).toFunctor.map ((app R).toFunctor.map α))
    (hid : ∀ (R : B) (X : F.obj R),
      eqToHom (hobj (𝟙 R) X) ≫ (G.mapId R).hom.toNatTrans.app ((app R).toFunctor.obj X) =
        (app R).toFunctor.map ((F.mapId R).hom.toNatTrans.app X))
    (hcomp : ∀ {R S T : B} (f : R ⟶ S) (g : S ⟶ T) (X : F.obj R),
      eqToHom (hobj (f ≫ g) X) ≫ (G.mapComp f g).hom.toNatTrans.app ((app R).toFunctor.obj X) =
        (app T).toFunctor.map ((F.mapComp f g).hom.toNatTrans.app X) ≫
          eqToHom (hobj g ((F.map f).toFunctor.obj X)) ≫
          (G.map g).toFunctor.map (eqToHom (hobj f X)))
    {R S : B} (f : R ⟶ S) :
    (mkOfEq app hobj hmap hid hcomp).naturality f =
      Cat.Hom.isoMk (NatIso.ofComponents (fun X => eqToIso (hobj f X)) (fun α => hmap f α)) :=
  (rfl)

lemma mkOfEq_naturality_hom_toNatTrans_app {B : Type u₁} [Bicategory.{w₁, v₁} B]
    [IsLocallyDiscrete B] {F G : B ⥤ᵖ Cat.{v, w}}
    (app : ∀ R : B, F.obj R ⟶ G.obj R)
    (hobj : ∀ {R S : B} (f : R ⟶ S) (X : F.obj R),
      (app S).toFunctor.obj ((F.map f).toFunctor.obj X) =
        (G.map f).toFunctor.obj ((app R).toFunctor.obj X))
    (hmap : ∀ {R S : B} (f : R ⟶ S) {X Y : F.obj R} (α : X ⟶ Y),
      (app S).toFunctor.map ((F.map f).toFunctor.map α) ≫ eqToHom (hobj f Y) =
        eqToHom (hobj f X) ≫ (G.map f).toFunctor.map ((app R).toFunctor.map α))
    (hid : ∀ (R : B) (X : F.obj R),
      eqToHom (hobj (𝟙 R) X) ≫ (G.mapId R).hom.toNatTrans.app ((app R).toFunctor.obj X) =
        (app R).toFunctor.map ((F.mapId R).hom.toNatTrans.app X))
    (hcomp : ∀ {R S T : B} (f : R ⟶ S) (g : S ⟶ T) (X : F.obj R),
      eqToHom (hobj (f ≫ g) X) ≫ (G.mapComp f g).hom.toNatTrans.app ((app R).toFunctor.obj X) =
        (app T).toFunctor.map ((F.mapComp f g).hom.toNatTrans.app X) ≫
          eqToHom (hobj g ((F.map f).toFunctor.obj X)) ≫
          (G.map g).toFunctor.map (eqToHom (hobj f X)))
    {R S : B} (f : R ⟶ S) (X : F.obj R) :
    ((mkOfEq app hobj hmap hid hcomp).naturality f).hom.toNatTrans.app X = eqToHom (hobj f X) :=
  (rfl)

lemma mkOfEq_naturality_inv_toNatTrans_app {B : Type u₁} [Bicategory.{w₁, v₁} B]
    [IsLocallyDiscrete B] {F G : B ⥤ᵖ Cat.{v, w}}
    (app : ∀ R : B, F.obj R ⟶ G.obj R)
    (hobj : ∀ {R S : B} (f : R ⟶ S) (X : F.obj R),
      (app S).toFunctor.obj ((F.map f).toFunctor.obj X) =
        (G.map f).toFunctor.obj ((app R).toFunctor.obj X))
    (hmap : ∀ {R S : B} (f : R ⟶ S) {X Y : F.obj R} (α : X ⟶ Y),
      (app S).toFunctor.map ((F.map f).toFunctor.map α) ≫ eqToHom (hobj f Y) =
        eqToHom (hobj f X) ≫ (G.map f).toFunctor.map ((app R).toFunctor.map α))
    (hid : ∀ (R : B) (X : F.obj R),
      eqToHom (hobj (𝟙 R) X) ≫ (G.mapId R).hom.toNatTrans.app ((app R).toFunctor.obj X) =
        (app R).toFunctor.map ((F.mapId R).hom.toNatTrans.app X))
    (hcomp : ∀ {R S T : B} (f : R ⟶ S) (g : S ⟶ T) (X : F.obj R),
      eqToHom (hobj (f ≫ g) X) ≫ (G.mapComp f g).hom.toNatTrans.app ((app R).toFunctor.obj X) =
        (app T).toFunctor.map ((F.mapComp f g).hom.toNatTrans.app X) ≫
          eqToHom (hobj g ((F.map f).toFunctor.obj X)) ≫
          (G.map g).toFunctor.map (eqToHom (hobj f X)))
    {R S : B} (f : R ⟶ S) (X : F.obj R) :
    ((mkOfEq app hobj hmap hid hcomp).naturality f).inv.toNatTrans.app X =
      eqToHom (hobj f X).symm :=
  (rfl)


end Pseudofunctor.StrongTrans

end CategoryTheory

/-! ### Pointwise equivalences of strong transformations -/

universe w₁ v₁ u₁
namespace CategoryTheory.Pseudofunctor.StrongTrans

open Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {F G : B ⥤ᵖ Cat.{v, w}}
variable (η : F ⟶ G) [∀ a, (η.app a).toFunctor.IsEquivalence]

/-- A strong transformation into `Cat` is an equivalence when each component functor is an
equivalence. Its inverse has the chosen quasi-inverse component functors; its unit and counit
are their chosen unit and counit isomorphisms. -/
-- Expose the record projections so its dependent unit/counit component equations can be stated;
-- its inverse naturality satisfies compatibility with the component counits.
@[expose] noncomputable def equivalenceOfIsEquivalence :
    Bicategory.Equivalence F G :=
  η.equivalenceMk
    (fun a => (η.app a).toFunctor.inv.toCatHom)
    (fun a => Cat.Hom.isoMk (η.app a).toFunctor.asEquivalence.unitIso)
    (fun a => Cat.Hom.isoMk (η.app a).toFunctor.asEquivalence.counitIso)
    (fun a => by
      apply Iso.ext
      ext X
      simpa [leftZigzagIso, leftZigzag, bicategoricalComp] using
        (η.app a).toFunctor.asEquivalence.functor_unit_comp X)

/-- The forward strong transformation is the original one. -/
@[simp]
lemma equivalenceOfIsEquivalence_hom :
    η.equivalenceOfIsEquivalence.hom = η := (rfl)

/-- The inverse component is the chosen quasi-inverse of the original component. -/
@[simp]
lemma equivalenceOfIsEquivalence_inv_app (a : B) :
    η.equivalenceOfIsEquivalence.inv.app a = (η.app a).toFunctor.inv.toCatHom := (rfl)

-- Keep the unit/counit component equations named: their dependent carriers do not have a
-- robust common simp normal form in importing modules.
/-- The forward unit component is the chosen component unit. -/
lemma equivalenceOfIsEquivalence_unit_hom_as_app (a : B) :
    η.equivalenceOfIsEquivalence.unit.hom.as.app a =
      (Cat.Hom.isoMk (η.app a).toFunctor.asEquivalence.unitIso).hom := (rfl)

/-- The inverse unit component is the inverse of the chosen component unit. -/
lemma equivalenceOfIsEquivalence_unit_inv_as_app (a : B) :
    η.equivalenceOfIsEquivalence.unit.inv.as.app a =
      (Cat.Hom.isoMk (η.app a).toFunctor.asEquivalence.unitIso).inv := (rfl)

/-- The forward counit component is the chosen component counit. -/
lemma equivalenceOfIsEquivalence_counit_hom_as_app (a : B) :
    η.equivalenceOfIsEquivalence.counit.hom.as.app a =
      (Cat.Hom.isoMk (η.app a).toFunctor.asEquivalence.counitIso).hom := (rfl)

/-- The inverse counit component is the inverse of the chosen component counit. -/
lemma equivalenceOfIsEquivalence_counit_inv_as_app (a : B) :
    η.equivalenceOfIsEquivalence.counit.inv.as.app a =
      (Cat.Hom.isoMk (η.app a).toFunctor.asEquivalence.counitIso).inv := (rfl)

/-- Mapping the inverse naturality cell by the target component gives a square compatible
with the original naturality cell and the component counits. -/
@[reassoc]
lemma map_equivalenceOfIsEquivalence_inv_naturality_hom_app_comp
    {a b : B} (f : a ⟶ b) (X : G.obj a) :
    (η.app b).toFunctor.map
        ((η.equivalenceOfIsEquivalence.inv.naturality f).hom.toNatTrans.app X) ≫
      (η.naturality f).hom.toNatTrans.app ((η.app a).toFunctor.inv.obj X) ≫
        (G.map f).toFunctor.map ((η.app a).toFunctor.asEquivalence.counit.app X) =
      (η.app b).toFunctor.asEquivalence.counit.app ((G.map f).toFunctor.obj X) := by
  have hc := congrArg (fun m => m.toNatTrans.app X)
    (η.equivalenceOfIsEquivalence.counit.hom.as.naturality f).symm
  simp only [Cat.Hom₂.comp_app, comp_naturality_hom_app, Cat.whiskerRight_app,
    Cat.whiskerLeft_app] at hc
  simp only [categoryStruct_id_naturality_hom, Cat.Hom₂.comp_app,
    equivalenceOfIsEquivalence_counit_hom_as_app, Cat.Hom.isoMk_hom,
    NatTrans.toCatHom₂_toNatTrans, Cat.rightUnitor_hom_toNatTrans,
    Cat.leftUnitor_inv_toNatTrans] at hc
  dsimp only [comp_app, categoryStruct_id_app, Cat.Hom.comp_toFunctor,
    Cat.Hom.id_toFunctor, Functor.comp_obj, Functor.id_obj,
    Functor.rightUnitor_hom_app, Functor.leftUnitor_inv_app] at hc
  rw [Category.comp_id, Category.assoc] at hc
  exact hc.trans (Category.comp_id _)

end CategoryTheory.Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory.Equivalence

open Pseudofunctor.StrongTrans

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {F G : B ⥤ᵖ Cat.{v, w}}

/-- The component at `a` of an equivalence of pseudofunctors into `Cat`, as an equivalence of
categories. Its counit is the component of `e.counit`; its unit is the adjointification of the
component of `e.unit` against that counit (`CategoryTheory.Equivalence.mk`). -/
-- Exposed so that its functor, inverse and counit are definitionally the components of `e.hom`,
-- `e.inv` and `e.counit`, as its projection lemmas state.
@[expose, simps! functor inverse counitIso]
noncomputable def appEquivalence (e : Bicategory.Equivalence F G) (a : B) :
    (F.obj a : Type w) ≌ G.obj a :=
  CategoryTheory.Equivalence.mk (e.hom.app a).toFunctor (e.inv.app a).toFunctor
    (Cat.Hom.toNatIso (isoApp e.unit a)) (Cat.Hom.toNatIso (isoApp e.counit a))

/-- The component functors of an equivalence of pseudofunctors into `Cat` are equivalences of
categories, with quasi-inverses the components of the inverse transformation. -/
lemma isEquivalence_hom_app (e : Bicategory.Equivalence F G) (a : B) :
    (e.hom.app a).toFunctor.IsEquivalence :=
  (e.appEquivalence a).isEquivalence_functor

/-- The component functors of the inverse of an equivalence of pseudofunctors into `Cat` are
equivalences of categories. -/
lemma isEquivalence_inv_app (e : Bicategory.Equivalence F G) (a : B) :
    (e.inv.app a).toFunctor.IsEquivalence :=
  (e.appEquivalence a).isEquivalence_inverse

end CategoryTheory.Bicategory.Equivalence
