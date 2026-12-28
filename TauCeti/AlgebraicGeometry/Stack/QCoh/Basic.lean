/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
public import TauCeti.AlgebraicGeometry.Stack.OfSheaf
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Evaluation
public import TauCeti.CategoryTheory.Sites.Descent.Yoneda

import TauCeti.CategoryTheory.Bicategory.Adjunction.Precomp

/-!
# Quasi-coherent modules on stacks

A quasi-coherent module `F` on a stack in groupoids `X` over schemes is a family of quasi-coherent
modules `F_x` on schemes `T`, one for every object `x` of `X(T)`, with isomorphisms
`F_{f^* x} ≅ f^* F_x` for the morphisms `f : T' ⟶ T`, natural in `x` and compatible with identities
and composition. Such a family is the same as a strong transformation from `X` to the pseudofunctor
`T ↦ QCoh(T)` of quasi-coherent modules on schemes, and a morphism of families is the same as a
modification. This is the definition made here (`TauCeti.AlgebraicGeometry.Stacks.QCoh`).

The Stacks Project defines a quasi-coherent module on `X` as a quasi-coherent module on the ringed
site `X_fppf` (Definition 96.11.1 (06WG)). A module `F` on this site is quasi-coherent if and only
if its pullback `x^* F` is quasi-coherent for every object `x` of `X` (Lemma 96.11.3 (06WI)), and
the families above are made of these pullbacks. Modules on the ringed site are not used here, and
the comparison of the two definitions is not proved.

Since a morphism of a fibre `X(T)` is an isomorphism, `F_x` depends on `x` up to the isomorphisms
`F_x ≅ F_y` given by the isomorphisms `x ≅ y`; in particular the automorphisms of `x` act on `F_x`.

Pullback along a morphism of stacks `f : X ⟶ Y` is precomposition: `(f^* F)_x = F_{f x}`. On the
stack of a scheme `U` a quasi-coherent module is determined by its value at the identity of `U`, by
the 2-Yoneda lemma, and this gives an equivalence with the quasi-coherent modules on `U`
(`TauCeti.AlgebraicGeometry.Stacks.QCoh.ofSchemeEquiv`), under which pullback along a morphism of
schemes is the usual pullback (`TauCeti.AlgebraicGeometry.Stacks.QCoh.pullbackOfSchemeIso`).

## Main declarations

In the namespace `TauCeti.AlgebraicGeometry.Stacks`:

* `QCoh X`: the category of quasi-coherent modules on a stack in groupoids `X`.
* `QCoh.value F T`: the functor `x ↦ F_x` on the fibre `X(T)`.
* `QCoh.restrictIso F f x`: the isomorphism `F_{f^* x} ≅ f^* F_x`, with its compatibilities
  `QCoh.restrictIso_hom_naturality`, `QCoh.restrictIso_hom_id` and `QCoh.restrictIso_hom_comp'`.
* `QCoh.homMk` and `QCoh.isoMk`: morphisms and isomorphisms `F ⟶ G` from families `F_x ⟶ G_x`
  compatible with the restriction isomorphisms.
* `QCoh.evaluation x`: the functor `F ↦ F_x`; an isomorphism `x ≅ y` induces an isomorphism of
  functors (`QCoh.evaluationCongr`).
* `QCoh.pullback f`: pullback along a morphism of stacks, with `QCoh.pullbackId`,
  `QCoh.pullbackComp` and `QCoh.pullbackCongr`; it is an equivalence if `f` is
  (`QCoh.isEquivalence_pullback`).
* `QCoh.ofSchemeEquiv U`: quasi-coherent modules on the stack of a scheme `U` are quasi-coherent
  modules on `U`.
* `QCoh.pullbackOfSchemeIso g`: the equivalence is compatible with pullback along morphisms of
  schemes.

## References

* [Stacks Project, Definition 96.11.1](https://stacks.math.columbia.edu/tag/06WG)
* [Stacks Project, Lemma 96.11.3](https://stacks.math.columbia.edu/tag/06WI)
-/

public noncomputable section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

universe u

namespace TauCeti.AlgebraicGeometry.Stacks

open _root_.AlgebraicGeometry StackInGroupoids
open TauCeti.AlgebraicGeometry.Descent (qcohPseudofunctor)

/-- **Quasi-coherent modules on a stack** `X` in groupoids over schemes: compatible families of
quasi-coherent modules `F_x` on schemes `T`, for the objects `x` of `X(T)`, that is, strong
transformations from `X` to the pseudofunctor `T ↦ QuasicoherentSheaf T`. Morphisms are
modifications, the families of morphisms `F_x ⟶ G_x` compatible with restriction.

The definition of the Stacks Project by modules on the ringed site of `X` (Definition 96.11.1
(06WG)) is not used, and the comparison with it is not proved here. -/
abbrev QCoh (X : StackInGroupoids.{u}) : Type (u + 1) :=
  X.toSchPseudofunctor ⟶ qcohPseudofunctor.{u}

namespace QCoh

variable {X Y Z : StackInGroupoids.{u}}

section Value

variable (F G : QCoh X)

/-- The values of a quasi-coherent module `F` on the objects of the fibre `X(T)`: the functor
`x ↦ F_x` to quasi-coherent modules on the scheme `T`. -/
@[expose]
def value (T : Scheme.{u}) : X.toSchPseudofunctor.obj (.mk (op T)) ⥤ QuasicoherentSheaf T :=
  (F.app (.mk (op T))).toFunctor

/-- The value of a morphism `φ : F ⟶ G` of quasi-coherent modules on `X` at the objects of the fibre
`X(T)`. -/
@[expose]
def valueMap {F G : QCoh X} (φ : F ⟶ G) (T : Scheme.{u}) : F.value T ⟶ G.value T :=
  (φ.as.app (.mk (op T))).toNatTrans

/-- The values of the identity are identities. -/
@[simp]
lemma valueMap_id (T : Scheme.{u}) : valueMap (𝟙 F) T = 𝟙 _ :=
  rfl

/-- The values of a composite are the composites of the values. -/
@[simp]
lemma valueMap_comp {F G H : QCoh X} (φ : F ⟶ G) (ψ : G ⟶ H) (T : Scheme.{u}) :
    valueMap (φ ≫ ψ) T = valueMap φ T ≫ valueMap ψ T :=
  rfl

/-- Morphisms of quasi-coherent modules on a stack are determined by their values. -/
@[ext]
lemma hom_ext {F G : QCoh X} {φ ψ : F ⟶ G}
    (h : ∀ (T : Scheme.{u}) (x : X.toSchPseudofunctor.obj (.mk (op T))),
      (valueMap φ T).app x = (valueMap ψ T).app x) : φ = ψ := by
  ext T x
  exact h T.as.unop x

variable {T T' T'' : Scheme.{u}}

/-- The restriction isomorphisms `F_{f^* x} ≅ f^* F_x` of a quasi-coherent module `F` on a stack,
for a morphism of schemes `f : T' ⟶ T` and an object `x` over `T`. -/
def restrictIso (f : T' ⟶ T) (x : X.toSchPseudofunctor.obj (.mk (op T))) :
    (F.value T').obj ((X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x) ≅
      (qcohPseudofunctor.map f.op.toLoc).toFunctor.obj ((F.value T).obj x) :=
  F.naturalityObjIso f.op.toLoc x

/-- The restriction isomorphisms are the naturality isomorphisms of the strong transformation. -/
lemma restrictIso_def (f : T' ⟶ T) (x : X.toSchPseudofunctor.obj (.mk (op T))) :
    F.restrictIso f x = F.naturalityObjIso f.op.toLoc x :=
  (rfl)

/-- The restriction isomorphisms are natural in the object. -/
@[reassoc]
lemma restrictIso_hom_naturality (f : T' ⟶ T) {x y : X.toSchPseudofunctor.obj (.mk (op T))}
    (φ : x ⟶ y) :
    (F.value T').map ((X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map φ) ≫
        (F.restrictIso f y).hom =
      (F.restrictIso f x).hom ≫
        (qcohPseudofunctor.map f.op.toLoc).toFunctor.map ((F.value T).map φ) :=
  F.naturalityObjIso_hom_naturality f.op.toLoc φ

/-- Morphisms of quasi-coherent modules on a stack are compatible with the restriction
isomorphisms. -/
@[reassoc]
lemma valueMap_app_comp_restrictIso_hom {F G : QCoh X} (φ : F ⟶ G) (f : T' ⟶ T)
    (x : X.toSchPseudofunctor.obj (.mk (op T))) :
    (valueMap φ T').app ((X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x) ≫
        (G.restrictIso f x).hom =
      (F.restrictIso f x).hom ≫
        (qcohPseudofunctor.map f.op.toLoc).toFunctor.map ((valueMap φ T).app x) :=
  Pseudofunctor.StrongTrans.app_comp_naturalityObjIso_hom φ f.op.toLoc x

/-- Build a morphism `F ⟶ G` of quasi-coherent modules on a stack from morphisms `F_x ⟶ G_x`,
natural in the object `x` of `X(T)` and compatible with the restriction isomorphisms. -/
def homMk {F G : QCoh X} (app : ∀ T : Scheme.{u}, F.value T ⟶ G.value T)
    (comm : ∀ ⦃T' T : Scheme.{u}⦄ (f : T' ⟶ T) (x : X.toSchPseudofunctor.obj (.mk (op T))),
      (app T').app ((X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x) ≫
          (G.restrictIso f x).hom =
        (F.restrictIso f x).hom ≫
          (qcohPseudofunctor.map f.op.toLoc).toFunctor.map ((app T).app x)) : F ⟶ G :=
  Pseudofunctor.StrongTrans.homOfNatTrans (fun T ↦ app T.as.unop) fun _ _ f x ↦ comm f.as.unop x

/-- The values of `homMk` are the given morphisms. -/
@[simp]
lemma valueMap_homMk {F G : QCoh X} (app : ∀ T : Scheme.{u}, F.value T ⟶ G.value T) (comm)
    (T : Scheme.{u}) : valueMap (homMk app comm) T = app T :=
  Pseudofunctor.StrongTrans.homOfNatTrans_as_app
    (η := F) (θ := G) (fun T ↦ app T.as.unop) _ (LocallyDiscrete.mk (op T))

/-- Build an isomorphism `F ≅ G` of quasi-coherent modules on a stack from isomorphisms `F_x ≅ G_x`,
natural in the object `x` of `X(T)` and compatible with the restriction isomorphisms. -/
def isoMk {F G : QCoh X} (app : ∀ T : Scheme.{u}, F.value T ≅ G.value T)
    (comm : ∀ ⦃T' T : Scheme.{u}⦄ (f : T' ⟶ T) (x : X.toSchPseudofunctor.obj (.mk (op T))),
      (app T').hom.app ((X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x) ≫
          (G.restrictIso f x).hom =
        (F.restrictIso f x).hom ≫
          (qcohPseudofunctor.map f.op.toLoc).toFunctor.map ((app T).hom.app x)) : F ≅ G :=
  Pseudofunctor.StrongTrans.isoOfNatIso (fun T ↦ app T.as.unop) fun _ _ f x ↦ comm f.as.unop x

/-- The values of `isoMk` are the given isomorphisms. -/
@[simp]
lemma valueMap_isoMk_hom {F G : QCoh X} (app : ∀ T : Scheme.{u}, F.value T ≅ G.value T) (comm)
    (T : Scheme.{u}) : valueMap (isoMk app comm).hom T = (app T).hom :=
  Pseudofunctor.StrongTrans.isoOfNatIso_hom_as_app
    (η := F) (θ := G) (fun T ↦ app T.as.unop) _ (LocallyDiscrete.mk (op T))

/-- The values of the inverse of `isoMk` are the inverses of the given isomorphisms. -/
@[simp]
lemma valueMap_isoMk_inv {F G : QCoh X} (app : ∀ T : Scheme.{u}, F.value T ≅ G.value T) (comm)
    (T : Scheme.{u}) : valueMap (isoMk app comm).inv T = (app T).inv :=
  Pseudofunctor.StrongTrans.isoOfNatIso_inv_as_app
    (η := F) (θ := G) (fun T ↦ app T.as.unop) _ (LocallyDiscrete.mk (op T))

/-- The restriction isomorphism along the identity is the unit isomorphism of `X`, up to that of the
pullback of quasi-coherent modules. -/
@[reassoc]
lemma restrictIso_hom_id (x : X.toSchPseudofunctor.obj (.mk (op T))) :
    (F.restrictIso (𝟙 T) x).hom ≫ (qcohPseudofunctor.mapId' (𝟙 T).op.toLoc
        rfl).hom.toNatTrans.app ((F.value T).obj x) =
      (F.value T).map
        ((X.toSchPseudofunctor.mapId' (𝟙 T).op.toLoc rfl).hom.toNatTrans.app x) := by
  rw [restrictIso_def, Pseudofunctor.StrongTrans.naturalityObjIso_hom]
  exact Pseudofunctor.StrongTrans.naturality_id'_hom_app_comp_mapId'_hom_app F _ rfl x

/-- **The cocycle condition**: the restriction isomorphism along a composite `h = g ≫ f` is the
composite of those along `f` and `g`, up to the composition isomorphisms of `X` and of the pullback
of quasi-coherent modules. -/
lemma restrictIso_hom_comp' (g : T'' ⟶ T') (f : T' ⟶ T) (h : T'' ⟶ T)
    (hh : f.op.toLoc ≫ g.op.toLoc = h.op.toLoc) (x : X.toSchPseudofunctor.obj (.mk (op T))) :
    (F.restrictIso h x).hom =
      (F.value T'').map ((X.toSchPseudofunctor.mapComp' f.op.toLoc g.op.toLoc h.op.toLoc
          hh).hom.toNatTrans.app x) ≫
        (F.restrictIso g ((X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x)).hom ≫
          (qcohPseudofunctor.map g.op.toLoc).toFunctor.map (F.restrictIso f x).hom ≫
            (qcohPseudofunctor.mapComp' f.op.toLoc g.op.toLoc h.op.toLoc
              hh).inv.toNatTrans.app ((F.value T).obj x) :=
  F.naturalityObjIso_hom_comp' f.op.toLoc g.op.toLoc h.op.toLoc hh x

/-- Evaluation at an object `x` of `X(T)`, as a functor from the quasi-coherent modules on `X` to
those on `T`. -/
@[expose]
def evaluation (x : X.toSchPseudofunctor.obj (.mk (op T))) : QCoh X ⥤ QuasicoherentSheaf T :=
  Pseudofunctor.StrongTrans.evaluation qcohPseudofunctor.{u} x

/-- Evaluation at `x` sends `F` to its value at `x`. -/
@[simp]
lemma evaluation_obj (x : X.toSchPseudofunctor.obj (.mk (op T))) :
    (evaluation x).obj F = (F.value T).obj x :=
  rfl

/-- Evaluation at `x` sends a morphism to its value at `x`. -/
@[simp]
lemma evaluation_map (x : X.toSchPseudofunctor.obj (.mk (op T))) {F G : QCoh X} (φ : F ⟶ G) :
    (evaluation x).map φ = (valueMap φ T).app x :=
  rfl

/-- Evaluations at isomorphic objects of `X(T)` are isomorphic: the component at `F` is the value of
`F` at the isomorphism. -/
@[expose]
def evaluationCongr {x y : X.toSchPseudofunctor.obj (.mk (op T))} (e : x ≅ y) :
    evaluation x ≅ evaluation y :=
  Pseudofunctor.StrongTrans.evaluationCongr qcohPseudofunctor.{u} e

/-- The components of `evaluationCongr e` are the values at `e`. -/
@[simp]
lemma evaluationCongr_hom_app {x y : X.toSchPseudofunctor.obj (.mk (op T))} (e : x ≅ y) :
    (evaluationCongr e).hom.app F = (F.value T).map e.hom :=
  rfl

/-- The components of the inverse of `evaluationCongr e` are the values at the inverse of `e`. -/
@[simp]
lemma evaluationCongr_inv_app {x y : X.toSchPseudofunctor.obj (.mk (op T))} (e : x ≅ y) :
    (evaluationCongr e).inv.app F = (F.value T).map e.inv :=
  rfl

/-- Evaluation at the restriction of an object `x` is the pullback of evaluation at `x`. -/
def evaluationMapIso (f : T' ⟶ T) (x : X.toSchPseudofunctor.obj (.mk (op T))) :
    evaluation ((X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x) ≅
      evaluation x ⋙ (qcohPseudofunctor.map f.op.toLoc).toFunctor :=
  Pseudofunctor.StrongTrans.evaluationMapIso qcohPseudofunctor.{u} f.op.toLoc x

/-- The components of `evaluationMapIso` are the restriction isomorphisms. -/
@[simp]
lemma evaluationMapIso_hom_app (f : T' ⟶ T) (x : X.toSchPseudofunctor.obj (.mk (op T))) :
    (evaluationMapIso f x).hom.app F = (F.restrictIso f x).hom :=
  Pseudofunctor.StrongTrans.evaluationMapIso_hom_app _ f.op.toLoc x F

/-- The components of the inverse of `evaluationMapIso` are the inverses of the restriction
isomorphisms. -/
@[simp]
lemma evaluationMapIso_inv_app (f : T' ⟶ T) (x : X.toSchPseudofunctor.obj (.mk (op T))) :
    (evaluationMapIso f x).inv.app F = (F.restrictIso f x).inv :=
  Pseudofunctor.StrongTrans.evaluationMapIso_inv_app _ f.op.toLoc x F

end Value

section Pullback

/-- **Pullback of quasi-coherent modules** along a morphism of stacks `f : X ⟶ Y`: the value of
`f^* F` at `x` is the value of `F` at `f x`. -/
@[expose]
def pullback (f : Hom X Y) : QCoh Y ⥤ QCoh X :=
  precomp (B := SchPseudofunctor.{u}) qcohPseudofunctor.{u} f

/-- The values of a pullback. -/
@[simp]
lemma value_pullback_obj (f : Hom X Y) (F : QCoh Y) (T : Scheme.{u}) :
    ((pullback f).obj F).value T = (f.app (.mk (op T))).toFunctor ⋙ F.value T :=
  rfl

/-- The values of the pullback of a morphism. -/
@[simp]
lemma valueMap_pullback_map (f : Hom X Y) {F G : QCoh Y} (φ : F ⟶ G) (T : Scheme.{u}) :
    valueMap ((pullback f).map φ) T =
      Functor.whiskerLeft (f.app (.mk (op T))).toFunctor (valueMap φ T) :=
  rfl

/-- Pullback along `f : X ⟶ Y` followed by evaluation at `x` is evaluation at `f x`. -/
lemma pullback_comp_evaluation (f : Hom X Y) {T : Scheme.{u}}
    (x : X.toSchPseudofunctor.obj (.mk (op T))) :
    pullback f ⋙ evaluation x = evaluation ((f.app (.mk (op T))).toFunctor.obj x) :=
  Pseudofunctor.StrongTrans.precomp_comp_evaluation qcohPseudofunctor.{u} f x

/-- The restriction isomorphisms of a pullback. -/
@[simp]
lemma restrictIso_pullback_obj_hom (f : Hom X Y) (F : QCoh Y) {T T' : Scheme.{u}} (g : T' ⟶ T)
    (x : X.toSchPseudofunctor.obj (.mk (op T))) :
    (((pullback f).obj F).restrictIso g x).hom =
      (F.value T').map (f.naturalityObjIso g.op.toLoc x).hom ≫
        (F.restrictIso g ((f.app (.mk (op T))).toFunctor.obj x)).hom := by
  rw [restrictIso_def, restrictIso_def, Pseudofunctor.StrongTrans.naturalityObjIso_hom,
    Pseudofunctor.StrongTrans.naturalityObjIso_hom, Pseudofunctor.StrongTrans.naturalityObjIso_hom]
  exact Pseudofunctor.StrongTrans.comp_naturality_hom_app f F g.op.toLoc x

variable (X) in
/-- Pullback along the identity is isomorphic to the identity. -/
def pullbackId : pullback (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) ≅ 𝟭 (QCoh X) :=
  leftUnitorNatIso (B := SchPseudofunctor.{u}) _ _

/-- The components of `pullbackId` are identities. -/
@[simp]
lemma valueMap_pullbackId_hom_app (F : QCoh X) (T : Scheme.{u})
    (x : X.toSchPseudofunctor.obj (.mk (op T))) :
    (valueMap ((pullbackId X).hom.app F) T).app x = 𝟙 _ :=
  (rfl)

/-- The components of the inverse of `pullbackId` are identities. -/
@[simp]
lemma valueMap_pullbackId_inv_app (F : QCoh X) (T : Scheme.{u})
    (x : X.toSchPseudofunctor.obj (.mk (op T))) :
    (valueMap ((pullbackId X).inv.app F) T).app x = 𝟙 _ :=
  (rfl)

/-- Pullback along a composite is the composite of the pullbacks. -/
def pullbackComp (f : Hom X Y) (g : Hom Y Z) :
    pullback (Pseudofunctor.StrongTrans.vcomp f g) ≅ pullback g ⋙ pullback f :=
  associatorNatIsoRight (B := SchPseudofunctor.{u}) f g _

/-- The components of `pullbackComp` are identities. -/
@[simp]
lemma valueMap_pullbackComp_hom_app (f : Hom X Y) (g : Hom Y Z) (F : QCoh Z) (T : Scheme.{u})
    (x : X.toSchPseudofunctor.obj (.mk (op T))) :
    (valueMap ((pullbackComp f g).hom.app F) T).app x = 𝟙 _ :=
  (rfl)

/-- The components of the inverse of `pullbackComp` are identities. -/
@[simp]
lemma valueMap_pullbackComp_inv_app (f : Hom X Y) (g : Hom Y Z) (F : QCoh Z) (T : Scheme.{u})
    (x : X.toSchPseudofunctor.obj (.mk (op T))) :
    (valueMap ((pullbackComp f g).inv.app F) T).app x = 𝟙 _ :=
  (rfl)

/-- Isomorphic morphisms of stacks have isomorphic pullback functors. -/
def pullbackCongr {f g : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor} (e : f ≅ g) :
    pullback f ≅ pullback g :=
  (precomposing (B := SchPseudofunctor.{u}) _ _ _).mapIso e

/-- The component of `pullbackCongr e` at `F` and `x` is the value of `F` at the isomorphism
`f x ≅ g x` given by `e`. -/
@[simp]
lemma valueMap_pullbackCongr_hom_app {f g : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    (e : f ≅ g) (F : QCoh Y) (T : Scheme.{u}) (x : X.toSchPseudofunctor.obj (.mk (op T))) :
    (valueMap ((pullbackCongr e).hom.app F) T).app x =
      (F.value T).map ((e.hom.as.app (.mk (op T))).toNatTrans.app x) :=
  (rfl)

/-- The component of the inverse of `pullbackCongr e` at `F` and `x` is the value of `F` at the
isomorphism `g x ≅ f x` given by the inverse of `e`. -/
@[simp]
lemma valueMap_pullbackCongr_inv_app {f g : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    (e : f ≅ g) (F : QCoh Y) (T : Scheme.{u}) (x : X.toSchPseudofunctor.obj (.mk (op T))) :
    (valueMap ((pullbackCongr e).inv.app F) T).app x =
      (F.value T).map ((e.inv.as.app (.mk (op T))).toNatTrans.app x) :=
  (rfl)

/-- Pullback along an equivalence of stacks is an equivalence of categories. -/
theorem isEquivalence_pullback {f : Hom X Y} (hf : f.IsFiberwiseEquiv) :
    (pullback f).IsEquivalence :=
  have (T : LocallyDiscrete Scheme.{u}ᵒᵖ) : (f.app T).toFunctor.IsEquivalence :=
    (Hom.isFiberwiseEquiv_iff f).1 hf T.as.unop
  (Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence f).isEquivalence_precomp _

end Pullback

section OfScheme

variable (U : Scheme.{u})

/-- **Quasi-coherent modules on the stack of a scheme** `U` are quasi-coherent modules on `U`: the
equivalence sends `F` to its value at the identity of `U`, and its inverse sends a quasi-coherent
module `M` on `U` to the family of the pullbacks `f^* M`, for `f : T ⟶ U`. -/
def ofSchemeEquiv : QCoh (ofScheme U) ≌ QuasicoherentSheaf U :=
  qcohPseudofunctor.yonedaEquiv.{u + 1} U

/-- The functor of `ofSchemeEquiv` is evaluation at the identity. -/
@[simp]
lemma ofSchemeEquiv_functor :
    (ofSchemeEquiv U).functor = evaluation ((ofScheme.objEquiv U U).symm (𝟙 U)) := by
  rw [ofScheme.objEquiv_eq_ofPresheaf_objEquiv]
  -- `QCoh.evaluation` at the object of a section is `Pseudofunctor.StrongTrans.sectionEvaluation`
  -- at this section, by definition of both. The pseudofunctor of `ofScheme U` is
  -- `ofPresheaf (yoneda.obj U)` by `ofScheme_toSchPseudofunctor`, which also holds by definition.
  exact qcohPseudofunctor.yonedaEquiv_functor U

/-- The inverse of `ofSchemeEquiv` sends a quasi-coherent module `M` on `U` to the family of its
pullbacks along the morphisms to `U`. -/
@[simp]
lemma ofSchemeEquiv_inverse :
    (ofSchemeEquiv U).inverse = qcohPseudofunctor.yonedaPullback.{u + 1} U :=
  -- The pseudofunctor of `ofScheme U` is `ofPresheaf (yoneda.obj U)` by definition; this is
  -- `ofScheme_toSchPseudofunctor`.
  qcohPseudofunctor.yonedaEquiv_inverse U

variable {U} {V : Scheme.{u}}

/-- Pullback along `g : V ⟶ U` followed by `ofSchemeEquiv V` is evaluation at the restriction along
`g` of the identity of `U`. -/
lemma pullback_comp_ofSchemeEquiv_functor (g : V ⟶ U) :
    pullback (ofSheafMap (Scheme.fppfTopology.yoneda.map g) : Hom (ofScheme V) (ofScheme U)) ⋙
        (ofSchemeEquiv V).functor =
      evaluation (((ofScheme U).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
        ((ofScheme.objEquiv U U).symm (𝟙 U))) :=
  -- The source of `ofSheafMap (yoneda.map g)` is `ofScheme V` only after unfolding `ofScheme`, so
  -- the steps are composed as terms rather than with `rw`.
  (congrArg (pullback _ ⋙ ·) (ofSchemeEquiv_functor V)).trans <|
    (pullback_comp_evaluation _ _).trans <|
      congrArg evaluation (ofSheafMap_yoneda_map_app_toFunctor_obj_id g)

/-- `ofSchemeEquiv U` followed by pullback along `g : V ⟶ U` is evaluation at the identity of `U`
followed by the restriction functor of `qcohPseudofunctor`. -/
lemma ofSchemeEquiv_functor_comp_pullback (g : V ⟶ U) :
    (ofSchemeEquiv U).functor ⋙ QuasicoherentSheaf.pullback g =
      evaluation ((ofScheme.objEquiv U U).symm (𝟙 U)) ⋙
        (qcohPseudofunctor.map g.op.toLoc).toFunctor :=
  congrArg₂ (· ⋙ ·) (ofSchemeEquiv_functor U)
    (Descent.qcohPseudofunctor_map_toFunctor g.op.toLoc).symm

/-- Under the equivalences `ofSchemeEquiv`, pullback along the morphism of stacks given by a
morphism of schemes `g : V ⟶ U` is pullback of quasi-coherent modules along `g`. -/
def pullbackOfSchemeIso (g : V ⟶ U) :
    pullback (ofSheafMap (Scheme.fppfTopology.yoneda.map g) : Hom (ofScheme V) (ofScheme U)) ⋙
        (ofSchemeEquiv V).functor ≅
      (ofSchemeEquiv U).functor ⋙ QuasicoherentSheaf.pullback g :=
  eqToIso (pullback_comp_ofSchemeEquiv_functor g) ≪≫ evaluationMapIso g _ ≪≫
    eqToIso (ofSchemeEquiv_functor_comp_pullback g).symm

/-- Up to the identifications of objects, the component of `pullbackOfSchemeIso g` at `F` is the
restriction isomorphism of `F` along `g`. -/
lemma pullbackOfSchemeIso_hom_app (g : V ⟶ U) (F : QCoh (ofScheme U)) :
    (pullbackOfSchemeIso g).hom.app F =
      eqToHom (Functor.congr_obj (pullback_comp_ofSchemeEquiv_functor g) F) ≫
        (F.restrictIso g ((ofScheme.objEquiv U U).symm (𝟙 U))).hom ≫
          eqToHom (Functor.congr_obj (ofSchemeEquiv_functor_comp_pullback g).symm F) :=
  -- The functors in the middle of `pullbackOfSchemeIso` agree with the ones in the statements of the
  -- lemmas only after unfolding `ofScheme`, so `simp` cannot take the composite apart.
  congrArg₂ (· ≫ ·) (eqToHom_app (pullback_comp_ofSchemeEquiv_functor g) F)
    (congrArg₂ (· ≫ ·) (evaluationMapIso_hom_app F g _)
      (eqToHom_app (ofSchemeEquiv_functor_comp_pullback g).symm F))

/-- Up to the identifications of objects, the component of the inverse of `pullbackOfSchemeIso g` at
`F` is the inverse of the restriction isomorphism of `F` along `g`. -/
lemma pullbackOfSchemeIso_inv_app (g : V ⟶ U) (F : QCoh (ofScheme U)) :
    (pullbackOfSchemeIso g).inv.app F =
      eqToHom (Functor.congr_obj (ofSchemeEquiv_functor_comp_pullback g) F) ≫
        (F.restrictIso g ((ofScheme.objEquiv U U).symm (𝟙 U))).inv ≫
          eqToHom (Functor.congr_obj (pullback_comp_ofSchemeEquiv_functor g).symm F) :=
  -- As for `pullbackOfSchemeIso_hom_app`, `simp` cannot take the composite apart.
  (Category.assoc _ _ _).trans <|
    congrArg₂ (· ≫ ·) (eqToHom_app (ofSchemeEquiv_functor_comp_pullback g) F)
      (congrArg₂ (· ≫ ·) (evaluationMapIso_inv_app F g _)
        (eqToHom_app (pullback_comp_ofSchemeEquiv_functor g).symm F))

end OfScheme

end QCoh

end TauCeti.AlgebraicGeometry.Stacks
