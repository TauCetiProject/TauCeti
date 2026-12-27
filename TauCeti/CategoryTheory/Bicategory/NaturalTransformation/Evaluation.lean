/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-!
# Evaluation of strong transformations into `Cat`

Let `F` and `G` be pseudofunctors from a bicategory `B` to `Cat`. A strong transformation
`η : F ⟶ G` has a value `η_x` in `G(a)` at every object `x` of `F(a)`, with isomorphisms
`η_{f x} ≅ f η_x` for the `1`-morphisms `f : a ⟶ b` of `B`, and a modification `η ⟶ θ` is a family
of morphisms `η_x ⟶ θ_x` which is natural in `x` and compatible with these isomorphisms. This file
gives the evaluation `η ↦ η_x` as a functor, its dependence on `x`, and the construction of
modifications from their components.

## Main declarations

In the namespace `CategoryTheory.Pseudofunctor.StrongTrans`:

* `homOfNatTrans` and `isoOfNatIso`: modifications and invertible modifications from natural
  transformations and natural isomorphisms between the component functors which are compatible with
  `naturalityObjIso`.
* `evaluation G x`: the functor `η ↦ η_x` from strong transformations `F ⟶ G` to `G(a)`.
* `evaluationCongr`, `evaluationMapIso` and `precompCompEvaluationIso`: evaluation at isomorphic
  objects, at the image of an object under a `1`-morphism of `B`, and after precomposition with a
  strong transformation.
-/

public section

universe w v w₁ v₁ u₁

namespace CategoryTheory.Pseudofunctor.StrongTrans

open Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {E F G : B ⥤ᵖ Cat.{v, w}}

section Mk

variable {η θ : F ⟶ G}

/-- Build a modification `η ⟶ θ` between strong transformations into `Cat` from natural
transformations between the component functors which are compatible with the naturality
isomorphisms `naturalityObjIso` of `η` and `θ`. -/
def homOfNatTrans (app : ∀ a, (η.app a).toFunctor ⟶ (θ.app a).toFunctor)
    (comm : ∀ ⦃a b : B⦄ (f : a ⟶ b) (x : F.obj a),
      (app b).app ((F.map f).toFunctor.obj x) ≫ (θ.naturalityObjIso f x).hom =
        (η.naturalityObjIso f x).hom ≫ (G.map f).toFunctor.map ((app a).app x)) : η ⟶ θ where
  as :=
    { app a := (app a).toCatHom₂
      naturality f := Cat.whiskerLeft_comp_eq_comp_whiskerRight _ _ _ _ fun x ↦ by
        have h := comm f x
        rw [naturalityObjIso_hom, naturalityObjIso_hom] at h
        -- `h` matches the goal after unfolding the composite functors in `Cat`.
        exact h }

/-- The components of `homOfNatTrans` are the given natural transformations. -/
@[simp]
lemma homOfNatTrans_as_app (app : ∀ a, (η.app a).toFunctor ⟶ (θ.app a).toFunctor) (comm) (a : B) :
    ((homOfNatTrans app comm).as.app a).toNatTrans = app a :=
  (rfl)

/-- Build an invertible modification `η ≅ θ` between strong transformations into `Cat` from natural
isomorphisms between the component functors which are compatible with the naturality isomorphisms
`naturalityObjIso` of `η` and `θ`. -/
def isoOfNatIso (app : ∀ a, (η.app a).toFunctor ≅ (θ.app a).toFunctor)
    (comm : ∀ ⦃a b : B⦄ (f : a ⟶ b) (x : F.obj a),
      (app b).hom.app ((F.map f).toFunctor.obj x) ≫ (θ.naturalityObjIso f x).hom =
        (η.naturalityObjIso f x).hom ≫ (G.map f).toFunctor.map ((app a).hom.app x)) : η ≅ θ where
  hom := homOfNatTrans (fun a ↦ (app a).hom) comm
  inv := homOfNatTrans (fun a ↦ (app a).inv) fun a b f x ↦
    (CommSq.horiz_inv (f := (app b).app _) (i := (G.map f).toFunctor.mapIso ((app a).app x))
      ⟨comm f x⟩).w
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

/-- The components of `isoOfNatIso` are the given natural isomorphisms. -/
@[simp]
lemma isoOfNatIso_hom_as_app (app : ∀ a, (η.app a).toFunctor ≅ (θ.app a).toFunctor) (comm)
    (a : B) : ((isoOfNatIso app comm).hom.as.app a).toNatTrans = (app a).hom :=
  (rfl)

/-- The components of the inverse of `isoOfNatIso` are the inverses of the given natural
isomorphisms. -/
@[simp]
lemma isoOfNatIso_inv_as_app (app : ∀ a, (η.app a).toFunctor ≅ (θ.app a).toFunctor) (comm)
    (a : B) : ((isoOfNatIso app comm).inv.as.app a).toNatTrans = (app a).inv :=
  (rfl)

end Mk

section Evaluation

variable (G) {a b : B}

/-- Evaluation at an object `x` of `F(a)`, as a functor from the category of strong transformations
`F ⟶ G` to `G(a)`: it sends `η` to its value at `x`, and a modification to its component at `x`. -/
@[expose, simps]
def evaluation (x : F.obj a) : (F ⟶ G) ⥤ G.obj a where
  obj η := (η.app a).toFunctor.obj x
  map m := (m.as.app a).toNatTrans.app x

/-- Evaluations at isomorphic objects of `F(a)` are isomorphic: the component at `η` is the image of
the isomorphism under `η`. -/
@[expose, simps!]
def evaluationCongr {x y : F.obj a} (e : x ≅ y) : evaluation G x ≅ evaluation G y :=
  NatIso.ofComponents (fun η ↦ (η.app a).toFunctor.mapIso e) fun m ↦
    ((m.as.app a).toNatTrans.naturality e.hom).symm

/-- Evaluation at the image of `x` under a `1`-morphism `f : a ⟶ b` is evaluation at `x` followed by
the functor `G(f)`. -/
noncomputable def evaluationMapIso (f : a ⟶ b) (x : F.obj a) :
    evaluation G ((F.map f).toFunctor.obj x) ≅ evaluation G x ⋙ (G.map f).toFunctor :=
  NatIso.ofComponents (fun η ↦ η.naturalityObjIso f x) fun m ↦ app_comp_naturalityObjIso_hom m f x

/-- The components of `evaluationMapIso` are the naturality isomorphisms. -/
@[simp]
lemma evaluationMapIso_hom_app (f : a ⟶ b) (x : F.obj a) (η : F ⟶ G) :
    (evaluationMapIso G f x).hom.app η = (η.naturalityObjIso f x).hom :=
  (rfl)

/-- The components of the inverse of `evaluationMapIso` are the inverses of the naturality
isomorphisms. -/
@[simp]
lemma evaluationMapIso_inv_app (f : a ⟶ b) (x : F.obj a) (η : F ⟶ G) :
    (evaluationMapIso G f x).inv.app η = (η.naturalityObjIso f x).inv :=
  (rfl)

/-- Precomposition with a strong transformation `θ : E ⟶ F` followed by evaluation at `x` is
evaluation at the image of `x` under `θ`. The two functors agree by definition, because the
components of a composite of strong transformations are the composites of the components. -/
lemma precomp_comp_evaluation (θ : E ⟶ F) (x : E.obj a) :
    precomp G θ ⋙ evaluation G x = evaluation G ((θ.app a).toFunctor.obj x) :=
  rfl

/-- The equality `precomp_comp_evaluation`, as an isomorphism of functors with identity
components. -/
def precompCompEvaluationIso (θ : E ⟶ F) (x : E.obj a) :
    precomp G θ ⋙ evaluation G x ≅ evaluation G ((θ.app a).toFunctor.obj x) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
    (Category.comp_id _).trans (Category.id_comp _).symm

/-- The components of `precompCompEvaluationIso` are identities. -/
@[simp]
lemma precompCompEvaluationIso_hom_app (θ : E ⟶ F) (x : E.obj a) (η : F ⟶ G) :
    (precompCompEvaluationIso G θ x).hom.app η = 𝟙 _ :=
  (rfl)

/-- The components of the inverse of `precompCompEvaluationIso` are identities. -/
@[simp]
lemma precompCompEvaluationIso_inv_app (θ : E ⟶ F) (x : E.obj a) (η : F ⟶ G) :
    (precompCompEvaluationIso G θ x).inv.app η = 𝟙 _ :=
  (rfl)

end Evaluation

end CategoryTheory.Pseudofunctor.StrongTrans
