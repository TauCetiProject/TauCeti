/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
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
* `evaluationCongr` and `evaluationMapIso`: evaluation at isomorphic objects, and at the image of an
  object under a `1`-morphism of `B`.
* `jointlyFaithful_evaluation`: a modification is determined by its values.
* `epi_of_forall_epi_app`: a modification is an epimorphism if its values are.
* `precomp_comp_evaluation`: evaluation after precomposition with a strong transformation.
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
        (η.naturalityObjIso f x).hom ≫ (G.map f).toFunctor.map ((app a).hom.app x)) : η ≅ θ :=
  isoMk (fun a ↦ Cat.Hom.isoMk (app a)) fun f ↦
    (homOfNatTrans (fun a ↦ (app a).hom) comm).as.naturality f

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

variable (F) in
/-- The evaluations at all objects are jointly faithful: a modification is determined by its
values. -/
lemma jointlyFaithful_evaluation :
    JointlyFaithful fun i : Σ a, F.obj a ↦ evaluation (F := F) G i.2 where
  map_injective h := by
    ext a x
    simp only [evaluation_map] at h
    exact h ⟨a, x⟩

variable {G} in
/-- A modification between strong transformations into `Cat` is an epimorphism if its values are. -/
theorem epi_of_forall_epi_app {η θ : F ⟶ G} (m : η ⟶ θ)
    (h : ∀ (a : B) (x : F.obj a), Epi ((m.as.app a).toNatTrans.app x)) : Epi m :=
  have (i : Σ a, F.obj a) : Epi ((evaluation G i.2).map m) := by
    rw [evaluation_map]
    exact h i.1 i.2
  (jointlyFaithful_evaluation F G).jointlyReflectEpimorphisms.epi m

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

end Evaluation

end CategoryTheory.Pseudofunctor.StrongTrans
