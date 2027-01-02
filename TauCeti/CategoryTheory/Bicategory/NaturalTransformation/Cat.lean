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
isomorphisms `e`: the component formulas
(`Cat.rightUnitor_trans_leftUnitor_symm_hom_app` and `_inv_app`), the unit and composition
conditions (`Cat.rightUnitor_trans_leftUnitor_symm_naturality_id`,
`Cat.rightUnitor_trans_leftUnitor_symm_naturality_comp`), pasting a modification square with
equality-transport cells (`Cat.pasting_rightUnitor_trans_leftUnitor_symm_eqToIso`), the pasting of
three squares (`Cat.pasteThreeSquares_app`) and of whiskered 2-cells
(`Cat.pasteSquareSquareTriangle_app`, `Cat.pasteSquareCancel_app`), and the
condition on an invertible modification with unitor components from a composite of two such
transformations to the identity
(`Cat.rightUnitor_trans_leftUnitor_symm_comp_modification`). The statements quantify over
arbitrary `1`-morphisms, so that they apply by unification to goals whose `1`-morphisms are values
of composite pseudofunctors, which `simp` and `rw` do not see through. The same reduction
handles identity and composite transport cells. The file also evaluates the naturality cell
of a composite strong transformation on objects, with the Cat endpoints made explicit, and
packages the components of a naturality isomorphism at an object
(`Pseudofunctor.StrongTrans.naturalityObjIso`), with their naturality and their composition
law along a composite (`Pseudofunctor.StrongTrans.naturalityObjIso_hom_comp'`), and the naturality
square of a modification on objects
(`Pseudofunctor.StrongTrans.app_comp_naturalityObjIso_hom`). The same isomorphisms are compatible
with `2`-morphisms, identities and composition
(`Pseudofunctor.StrongTrans.map_map₂_comp_naturalityObjIso_hom`,
`Pseudofunctor.StrongTrans.naturalityObjIso_id_hom_comp_mapId`,
`Pseudofunctor.StrongTrans.naturalityObjIso_comp_hom_comp_mapComp`). On objects, it also evaluates
the naturality cells of identity transformations (`Pseudofunctor.StrongTrans.id_naturality_hom_app`)
and the unit condition of a strong transformation at a `1`-morphism equal to an identity
(`Pseudofunctor.StrongTrans.naturality_id'_hom_app_comp_mapId'_hom_app`). It also shows stability
of essential images under the target functors (`Pseudofunctor.StrongTrans.map_obj_mem_essImage`),
conjugates pullbacks of morphisms by the naturality isomorphisms of a strong transformation,
and computes the image of a morphism between pullbacks along an identity transported back along
`mapId'` (`Pseudofunctor.StrongTrans.map_mapId'_inv_comp_comp_mapId'_hom`). When the values of
the target pseudofunctor are groupoids, every modification between strong transformations into it
is invertible (`Pseudofunctor.StrongTrans.isGroupoid_of_isGroupoid`). An invertible modification
into a discrete-valued pseudofunctor gives equality (`StrongTrans.eq_of_iso_of_isDiscrete`).
Composing an invertible modification with equalities of its source and target composes its
components with transports
(`Pseudofunctor.StrongTrans.whiskerRightIso_eqToIso_trans_trans_eqToIso_hom_as_app_toNatTrans_app`).
Compatibility of whiskered modifications with a `2`-cell, and the restriction of a `2`-cell along a
strong transformation, can be checked on components
(`Pseudofunctor.StrongTrans.whiskerRight_comp_whiskerLeft_eq_iff`,
`Pseudofunctor.StrongTrans.whiskerLeft_eq_iff`).

Strong transformations into `Cat` whose component functors are equivalences contain the identities
(`StrongTrans.isEquivalence_id_app`) and are stable under composition
(`StrongTrans.isEquivalence_comp_app`). That the component at an object is an equivalence is
invariant under invertible modifications (`StrongTrans.isEquivalence_app_of_iso`) and satisfies left
cancellation (`StrongTrans.isEquivalence_app_of_comp_iso`). A strong transformation into `Cat` is an
equivalence whenever its component functors are equivalences, for an arbitrary source bicategory.
Specializing `StrongTrans.equivalenceMk` to the chosen component quasi-inverses, units, and counits
gives `StrongTrans.equivalenceOfIsEquivalence`. Its inverse naturality satisfies compatibility with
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

/-- Pasting a modification naturality square in `Cat` with identity-component equality-transport
cells `ρ_ _ ≪≫ eqToIso _ ≪≫ (λ_ _).symm` preserves commutativity after replacing an index `x` by
an equal index `y`. -/
lemma pasting_rightUnitor_trans_leftUnitor_symm_eqToIso {I : Type*}
    {A A' B B' C C' : Cat.{v, w}} {x y : I} (hxy : x = y)
    (F : I → (A ⟶ A')) (G : I → (B ⟶ B')) (T : C ⟶ C')
    (s : A ⟶ B) (s' : A' ⟶ B') (e : A ⟶ C) (e_ : A' ⟶ C') (e' : B ⟶ C) (e'_ : B' ⟶ C')
    (m : s ≫ e' ⟶ e) (m' : s' ≫ e'_ ⟶ e_) (n : ∀ i, F i ≫ s' ⟶ s ≫ G i)
    (c : F y ≫ e_ ⟶ e ≫ T) (c' : G y ≫ e'_ ⟶ e' ≫ T)
    (hm : F y ◁ m' ≫ c =
      ((α_ _ _ _).inv ≫ n y ▷ e'_ ≫ (α_ _ _ _).hom ≫
        s ◁ c' ≫ (α_ _ _ _).inv) ≫ m ▷ T) :
    F x ◁ m' ≫ ((α_ (F x) (𝟙 A') e_).inv ≫
      (ρ_ (F x) ≪≫ eqToIso (congrArg F hxy) ≪≫ (λ_ (F y)).symm).hom ▷ e_ ≫
      (α_ (𝟙 A) (F y) e_).hom ≫ 𝟙 A ◁ c ≫ (α_ (𝟙 A) e T).inv) =
    ((α_ (F x) s' (𝟙 B' ≫ e'_)).inv ≫ n x ▷ (𝟙 B' ≫ e'_) ≫
      (α_ s (G x) (𝟙 B' ≫ e'_)).hom ≫ s ◁
        ((α_ (G x) (𝟙 B') e'_).inv ≫
          (ρ_ (G x) ≪≫ eqToIso (congrArg G hxy) ≪≫ (λ_ (G y)).symm).hom ▷ e'_ ≫
          (α_ (𝟙 B) (G y) e'_).hom ≫ 𝟙 B ◁ c' ≫ (α_ (𝟙 B) e' T).inv) ≫
      (α_ s (𝟙 B ≫ e') T).inv) ≫ m ▷ T := by
  subst hxy
  ext X
  simpa using congrArg (fun t ↦ t.toNatTrans.app X) hm

/-- The components in `Cat` of the pasting of three squares, that is, of the 2-cell in
`Bicategory.pasteThreeSquaresIso_hom`. -/
lemma pasteThreeSquares_app {A B' C' D' E' F' G' H' : Cat.{v, u}} {v' : A ⟶ B'} {π' : B' ⟶ C'}
    {b : C' ⟶ H'} {q : B' ⟶ D'} {r : D' ⟶ G'} {w : G' ⟶ H'} {u : A ⟶ E'} {v₁ : E' ⟶ D'}
    {r' : E' ⟶ F'} {v₂ : F' ⟶ G'} (e : π' ≫ b ⟶ q ≫ r ≫ w) (i : v' ≫ q ⟶ u ≫ v₁)
    (j : v₁ ≫ r ⟶ r' ≫ v₂) (x : A) :
    ((α_ _ _ _).hom ≫ v' ◁ e ≫ (α_ _ _ _).inv ≫ i ▷ (r ≫ w) ≫ (α_ _ _ _).hom ≫
      u ◁ ((α_ _ _ _).inv ≫ j ▷ w ≫ (α_ _ _ _).hom)).toNatTrans.app x =
      e.toNatTrans.app (v'.toFunctor.obj x) ≫
        w.toFunctor.map (r.toFunctor.map (i.toNatTrans.app x) ≫
          j.toNatTrans.app (u.toFunctor.obj x)) := by
  simp

/-- The components in `Cat` of the pasting of a 2-cell `i : η ≫ m ⟶ t ≫ n`, whiskered by `o`, a
2-cell `j : o ≫ t ⟶ c ≫ d ≫ k`, whiskered by `n`, and a 2-cell `l : k ≫ n ⟶ m'`, whiskered by `d`
and `c`. -/
lemma pasteSquareSquareTriangle_app {A B C D E₀ E H : Cat.{v, w}} {o : A ⟶ B} {η : B ⟶ C}
    {m : C ⟶ H} {t : B ⟶ E} {n : E ⟶ H} {c : A ⟶ D} {d : D ⟶ E₀} {k : E₀ ⟶ E}
    {m' : E₀ ⟶ H} (i : η ≫ m ⟶ t ≫ n) (j : o ≫ t ⟶ c ≫ d ≫ k) (l : k ≫ n ⟶ m') (x : A) :
    ((α_ _ _ _).hom ≫ o ◁ i ≫ (α_ _ _ _).inv ≫ j ▷ n ≫ (α_ _ _ _).hom ≫
      c ◁ ((α_ _ _ _).hom ≫ d ◁ l)).toNatTrans.app x =
      i.toNatTrans.app (o.toFunctor.obj x) ≫ n.toFunctor.map (j.toNatTrans.app x) ≫
        l.toNatTrans.app (d.toFunctor.obj (c.toFunctor.obj x)) := by
  simp

/-- The components in `Cat` of the 2-cell `o ≫ f ≫ i ⟶ c ≫ d ≫ k` obtained from 2-cells
`α : o ≫ f ⟶ c ≫ o'` and `β : o' ⟶ d ≫ k ≫ h` by composing with `i` and cancelling `h ≫ i` with
`u : h ≫ i ⟶ 𝟙 _`. -/
lemma pasteSquareCancel_app {A B D E₀ E F : Cat.{v, w}} {o : A ⟶ B} {f : B ⟶ F} {i : F ⟶ E}
    {c : A ⟶ D} {o' : D ⟶ F} {d : D ⟶ E₀} {k : E₀ ⟶ E} {h : E ⟶ F}
    (α : o ≫ f ⟶ c ≫ o') (β : o' ⟶ d ≫ k ≫ h) (u : h ≫ i ⟶ 𝟙 _) (x : A) :
    ((α_ _ _ _).inv ≫ (α ≫ c ◁ β) ▷ i ≫ (α_ _ _ _).hom ≫ c ◁ ((α_ _ _ _).hom ≫
      d ◁ ((α_ _ _ _).hom ≫ k ◁ u ≫ (ρ_ _).hom))).toNatTrans.app x =
      i.toFunctor.map (α.toNatTrans.app x ≫ β.toNatTrans.app (c.toFunctor.obj x)) ≫
        u.toNatTrans.app (k.toFunctor.obj (d.toFunctor.obj (c.toFunctor.obj x))) := by
  simp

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

/-- The naturality isomorphisms of a strong transformation into `Cat`, on an object, are compatible
with the images of `2`-morphisms. -/
@[reassoc]
lemma map_map₂_comp_naturalityObjIso_hom {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G : B ⥤ᵖ Cat.{v, w}} (η : F ⟶ G) {a b : B} {f g : a ⟶ b} (α : f ⟶ g) (X : F.obj a) :
    (η.app b).toFunctor.map ((F.map₂ α).toNatTrans.app X) ≫ (η.naturalityObjIso g X).hom =
      (η.naturalityObjIso f X).hom ≫ (G.map₂ α).toNatTrans.app ((η.app a).toFunctor.obj X) := by
  have h := congrArg (fun t ↦ t.toNatTrans.app X) (η.naturality_naturality α)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at h
  rw [naturalityObjIso_hom, naturalityObjIso_hom]
  -- `h` matches the goal after unfolding the composite functors in `Cat`.
  exact h

/-- The unit coherence of the naturality isomorphisms of a strong transformation into `Cat`, on an
object. -/
@[reassoc]
lemma naturalityObjIso_id_hom_comp_mapId {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G : B ⥤ᵖ Cat.{v, w}} (η : F ⟶ G) (a : B) (X : F.obj a) :
    (η.naturalityObjIso (𝟙 a) X).hom ≫
        (G.mapId a).hom.toNatTrans.app ((η.app a).toFunctor.obj X) =
      (η.app a).toFunctor.map ((F.mapId a).hom.toNatTrans.app X) := by
  have h := naturality_id'_hom_app_comp_mapId'_hom_app η (𝟙 a) rfl X
  rwa [mapId'_eq_mapId, mapId'_eq_mapId, ← naturalityObjIso_hom] at h

/-- The composition coherence of the naturality isomorphisms of a strong transformation into `Cat`,
on an object. -/
@[reassoc]
lemma naturalityObjIso_comp_hom_comp_mapComp {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G : B ⥤ᵖ Cat.{v, w}} (η : F ⟶ G) {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (X : F.obj a) :
    (η.naturalityObjIso (f ≫ g) X).hom ≫
        (G.mapComp f g).hom.toNatTrans.app ((η.app a).toFunctor.obj X) =
      (η.app c).toFunctor.map ((F.mapComp f g).hom.toNatTrans.app X) ≫
        (η.naturalityObjIso g ((F.map f).toFunctor.obj X)).hom ≫
          (G.map g).toFunctor.map (η.naturalityObjIso f X).hom := by
  have h := η.naturalityObjIso_hom_comp' f g _ rfl X
  rw [mapComp'_eq_mapComp, mapComp'_eq_mapComp] at h
  rw [h]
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

/-- The components of an invertible modification `i` between strong transformations into `Cat`,
composed with equalities of its source and of its target. The composite `e` and the endpoints `y`
and `z` of the component `k` of `i` are arguments with defining equations, so that the lemma applies
by unification without unfolding the strong transformations. -/
lemma whiskerRightIso_eqToIso_trans_trans_eqToIso_hom_as_app_toNatTrans_app
    {K : Type u₁} [Bicategory.{w₁, v₁} K] {F₁ F₂ F₃ : K ⥤ᵖ Cat.{v, w}} {a a' : F₁ ⟶ F₂}
    {b : F₂ ⟶ F₃} {c c' : F₁ ⟶ F₃} {e : a ≫ b ≅ c} {i : a' ≫ b ≅ c'} (ha : a = a') (hc : c' = c)
    (he : e = Bicategory.whiskerRightIso (eqToIso ha) b ≪≫ i ≪≫ eqToIso hc) (U : K) (x : F₁.obj U)
    {y : F₂.obj U} (hy : (a.app U).toFunctor.obj x = y) (hy' : (a'.app U).toFunctor.obj x = y)
    {z : F₃.obj U} (hz : z = (c.app U).toFunctor.obj x) (hz' : (c'.app U).toFunctor.obj x = z)
    (k : (b.app U).toFunctor.obj y ⟶ z)
    (hk : (i.hom.as.app U).toNatTrans.app x =
      (b.app U).toFunctor.map (eqToHom hy') ≫ k ≫ eqToHom hz'.symm) :
    (e.hom.as.app U).toNatTrans.app x = (b.app U).toFunctor.map (eqToHom hy) ≫ k ≫ eqToHom hz := by
  subst ha hc he hy hz'
  simpa using hk

/-- Let `γ : p ≫ α ⟶ q ≫ β` be a modification. Modifications `m₁ : φ ≫ p ⟶ ψ ≫ p` and
`m₂ : φ ≫ q ⟶ ψ ≫ q` are compatible with `γ` if and only if, for every object `k`, their components
at `k` are compatible with the components of `γ` at `φ k` and `ψ k`. -/
lemma whiskerRight_comp_whiskerLeft_eq_iff
    {B : Type u₁} [Bicategory.{w₁, v₁} B] {F G H K L : B ⥤ᵖ Cat.{v, w}} {α : F ⟶ H} {β : G ⟶ H}
    {p : L ⟶ F} {q : L ⟶ G} (γ : p ≫ α ⟶ q ≫ β) {φ ψ : K ⟶ L}
    (m₁ : φ ≫ p ⟶ ψ ≫ p) (m₂ : φ ≫ q ⟶ ψ ≫ q) :
    m₁ ▷ α ≫ (α_ _ _ _).hom ≫ ψ ◁ γ ≫ (α_ _ _ _).inv =
        (α_ _ _ _).hom ≫ φ ◁ γ ≫ (α_ _ _ _).inv ≫ m₂ ▷ β ↔
      ∀ (X : B) (k : K.obj X), (α.app X).toFunctor.map ((m₁.as.app X).toNatTrans.app k) ≫
          (γ.as.app X).toNatTrans.app ((ψ.app X).toFunctor.obj k) =
        (γ.as.app X).toNatTrans.app ((φ.app X).toFunctor.obj k) ≫
          (β.app X).toFunctor.map ((m₂.as.app X).toNatTrans.app k) := by
  -- The associators have identity components, and the component of a whiskered natural
  -- transformation at `k` is its component at the image of `k`, by definition. So the terms of
  -- `hl` and `hr` differ from the components of the two sides by identities, which live over
  -- objects that agree with those of the components of `γ` by definition.
  have hl (X : B) (k : K.obj X) :
      ((m₁ ▷ α ≫ (α_ _ _ _).hom ≫ ψ ◁ γ ≫ (α_ _ _ _).inv).as.app X).toNatTrans.app k =
        (α.app X).toFunctor.map ((m₁.as.app X).toNatTrans.app k) ≫
          (γ.as.app X).toNatTrans.app ((ψ.app X).toFunctor.obj k) :=
    congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _))
  have hr (X : B) (k : K.obj X) :
      (((α_ _ _ _).hom ≫ φ ◁ γ ≫ (α_ _ _ _).inv ≫ m₂ ▷ β).as.app X).toNatTrans.app k =
        (γ.as.app X).toNatTrans.app ((φ.app X).toFunctor.obj k) ≫
          (β.app X).toFunctor.map ((m₂.as.app X).toNatTrans.app k) :=
    (Category.id_comp _).trans (congrArg (_ ≫ ·) (Category.id_comp _))
  refine ⟨fun w X k ↦ ?_, fun h ↦ ?_⟩
  · rw [← hl, w, hr]
  · ext X k
    exact (hl X k).trans ((h X k).trans (hr X k).symm)

/-- Let `γ : p ≫ α ⟶ q ≫ β` be a modification, and let `c₁ : l ≫ p ⟶ a` and `c₂ : b ⟶ l ≫ q`. Then
the restriction of `γ` along `l` is the composite of `c₁`, `e : a ≫ α ⟶ b ≫ β` and `c₂` if and only
if, for every object `k`, the component of `γ` at `l k` is the composite of the components of `c₁`,
`e` and `c₂` at `k`. -/
lemma whiskerLeft_eq_iff
    {B : Type u₁} [Bicategory.{w₁, v₁} B] {F G H K L : B ⥤ᵖ Cat.{v, w}} {α : F ⟶ H} {β : G ⟶ H}
    {p : L ⟶ F} {q : L ⟶ G} (γ : p ≫ α ⟶ q ≫ β) (l : K ⟶ L) {a : K ⟶ F} {b : K ⟶ G}
    (c₁ : l ≫ p ⟶ a) (c₂ : b ⟶ l ≫ q) (e : a ≫ α ⟶ b ≫ β) :
    l ◁ γ = (α_ _ _ _).inv ≫ c₁ ▷ α ≫ e ≫ c₂ ▷ β ≫ (α_ _ _ _).hom ↔
      ∀ (X : B) (k : K.obj X), (γ.as.app X).toNatTrans.app ((l.app X).toFunctor.obj k) =
        (α.app X).toFunctor.map ((c₁.as.app X).toNatTrans.app k) ≫
          (e.as.app X).toNatTrans.app k ≫
            (β.app X).toFunctor.map ((c₂.as.app X).toNatTrans.app k) := by
  -- As in `whiskerRight_comp_whiskerLeft_eq_iff`, the associators have identity components, and the
  -- components of whiskerings are those of the whiskered modifications, by definition.
  have hr (X : B) (k : K.obj X) :
      (((α_ _ _ _).inv ≫ c₁ ▷ α ≫ e ≫ c₂ ▷ β ≫ (α_ _ _ _).hom).as.app X).toNatTrans.app k =
        (α.app X).toFunctor.map ((c₁.as.app X).toNatTrans.app k) ≫
          (e.as.app X).toNatTrans.app k ≫
            (β.app X).toFunctor.map ((c₂.as.app X).toNatTrans.app k) :=
    (Category.id_comp _).trans (congrArg (_ ≫ _ ≫ ·) (Category.comp_id _))
  refine ⟨fun w X k ↦ ?_, fun h ↦ ?_⟩
  · rw [← hr, ← w]
    rfl
  · ext X k
    exact (h X k).trans (hr X k).symm

end Pseudofunctor.StrongTrans

end CategoryTheory

/-! ### Pointwise equivalences of strong transformations -/

universe w₁ v₁ u₁
namespace CategoryTheory.Pseudofunctor.StrongTrans

open Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {F G : B ⥤ᵖ Cat.{v, w}}

/-- The components of the identity strong transformation are equivalences. -/
instance isEquivalence_id_app (a : B) : ((𝟙 F : F ⟶ F).app a).toFunctor.IsEquivalence := by
  rw [categoryStruct_id_app, Cat.Hom.id_toFunctor]
  infer_instance

/-- If the components at `a` of two strong transformations into `Cat` are equivalences, so is the
component at `a` of their composite. -/
instance isEquivalence_comp_app {H : B ⥤ᵖ Cat.{v, w}} (η : F ⟶ G) (θ : G ⟶ H) (a : B)
    [(η.app a).toFunctor.IsEquivalence] [(θ.app a).toFunctor.IsEquivalence] :
    ((η ≫ θ).app a).toFunctor.IsEquivalence := by
  rw [comp_app, Cat.Hom.comp_toFunctor]
  infer_instance

/-- If two strong transformations are isomorphic and the component of one of them at `a` is an
equivalence, so is that of the other. -/
theorem isEquivalence_app_of_iso {η θ : F ⟶ G} (e : η ≅ θ) (a : B)
    [(η.app a).toFunctor.IsEquivalence] : (θ.app a).toFunctor.IsEquivalence :=
  Functor.isEquivalence_of_iso (Cat.Hom.toNatIso (isoApp e a))

/-- **Left cancellation.** If `η ≫ θ` is isomorphic to `ζ` and the components of `θ` and `ζ` at `a`
are equivalences, so is that of `η`. -/
theorem isEquivalence_app_of_comp_iso {H : B ⥤ᵖ Cat.{v, w}} (η : F ⟶ G) (θ : G ⟶ H) {ζ : F ⟶ H}
    (e : η ≫ θ ≅ ζ) (a : B)
    [(θ.app a).toFunctor.IsEquivalence] [(ζ.app a).toFunctor.IsEquivalence] :
    (η.app a).toFunctor.IsEquivalence := by
  have h := isEquivalence_app_of_iso e.symm a
  rw [comp_app, Cat.Hom.comp_toFunctor] at h
  exact Functor.isEquivalence_of_comp_right _ (θ.app a).toFunctor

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

/-- Every component of the inverse strong transformation is an equivalence. -/
instance (a : B) : (η.equivalenceOfIsEquivalence.inv.app a).toFunctor.IsEquivalence := by
  rw [equivalenceOfIsEquivalence_inv_app, Functor.toCatHom_toFunctor]
  infer_instance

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

/-- The components of the inverse of the unit of an equivalence `E` whose forward morphism is
identified with `Φ`. -/
lemma whiskerRightIso_eqToIso_trans_unit_symm_hom_as_app_toNatTrans_app
    (E : Bicategory.Equivalence F G) {Φ : F ⟶ G} (h : E.hom = Φ) (a : B) (y : F.obj a) :
    ((Bicategory.whiskerRightIso (eqToIso h.symm) E.inv ≪≫ E.unit.symm).hom.as.app a).toNatTrans.app
        y = (E.inv.app a).toFunctor.map (eqToHom (by rw [h])) ≫
      (E.unit.inv.as.app a).toNatTrans.app y := by
  subst h
  simp only [Iso.trans_hom, whiskerRightIso_hom, eqToIso_refl, Iso.refl_hom, Iso.symm_hom,
    id_whiskerRight, Category.id_comp, eqToHom_refl, Functor.map_id]
  exact (Category.id_comp _).symm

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
