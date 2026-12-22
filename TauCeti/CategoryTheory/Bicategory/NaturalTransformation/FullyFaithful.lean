/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-!
# Postcomposition with a fully faithful strong transformation

Let `β : F ⟶ G` be a strong transformation of `Cat`-valued pseudofunctors whose components are
fully faithful functors. Then postcomposition with `β` is fully faithful on strong transformations
into `F`: a modification `φ ≫ β ⟶ φ' ≫ β` is the whiskering with `β` of a unique modification
`φ ⟶ φ'` (`CategoryTheory.Pseudofunctor.StrongTrans.fullyFaithfulPostcomp`). Its components are the
preimages under `β` of the given components.
-/

public section

universe w₁ v₁ u₁ v u

namespace CategoryTheory.Pseudofunctor.StrongTrans

open Bicategory
open scoped Pseudofunctor.StrongTrans

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {E F G : B ⥤ᵖ Cat.{v, u}} (β : F ⟶ G)

/-- The components of a modification whiskered with `β` are the images of its components. -/
lemma whiskerRight_as_app_toNatTrans_app {φ φ' : E ⟶ F} (Γ : φ ⟶ φ') (a : B) (x : E.obj a) :
    ((Γ ▷ β).as.app a).toNatTrans.app x =
      (β.app a).toFunctor.map ((Γ.as.app a).toNatTrans.app x) :=
  (rfl)

section

variable {β} (hβ : ∀ a, (β.app a).toFunctor.FullyFaithful) {φ φ' : E ⟶ F} (Γ : φ ≫ β ⟶ φ' ≫ β)

/-- The preimage under `β` of the component at `x` of a modification `φ ≫ β ⟶ φ' ≫ β`. -/
private def preimageApp {a : B} (x : E.obj a) :
    (φ.app a).toFunctor.obj x ⟶ (φ'.app a).toFunctor.obj x :=
  (hβ a).preimage ((Γ.as.app a).toNatTrans.app x)

private lemma map_preimageApp {a : B} (x : E.obj a) :
    (β.app a).toFunctor.map (preimageApp hβ Γ x) = (Γ.as.app a).toNatTrans.app x :=
  (hβ a).map_preimage _

private lemma preimageApp_naturality {a : B} {x y : E.obj a} (f : x ⟶ y) :
    (φ.app a).toFunctor.map f ≫ preimageApp hβ Γ y =
      preimageApp hβ Γ x ≫ (φ'.app a).toFunctor.map f :=
  (hβ a).map_injective <| by
    rw [Functor.map_comp, Functor.map_comp, map_preimageApp, map_preimageApp]
    exact (Γ.as.app a).toNatTrans.naturality f

private lemma preimageApp_comp_naturality {a b : B} (f : a ⟶ b) (x : E.obj a) :
    preimageApp hβ Γ ((E.map f).toFunctor.obj x) ≫ (φ'.naturality f).hom.toNatTrans.app x =
      (φ.naturality f).hom.toNatTrans.app x ≫ (F.map f).toFunctor.map (preimageApp hβ Γ x) := by
  -- after composition with the naturality isomorphism of `β` at `φ' x`, this is the compatibility
  -- of `Γ` with the naturality isomorphisms of `φ ≫ β` and `φ' ≫ β`
  refine (hβ b).map_injective
    ((cancel_mono (β.naturalityObjIso f ((φ'.app a).toFunctor.obj x)).hom).1 ?_)
  have h := app_comp_naturalityObjIso_hom Γ f x
  rw [naturalityObjIso_hom, naturalityObjIso_hom, comp_naturality_hom_app,
    comp_naturality_hom_app] at h
  have h' := β.naturalityObjIso_hom_naturality f (preimageApp hβ Γ x)
  rw [map_preimageApp, naturalityObjIso_hom, naturalityObjIso_hom] at h'
  rw [Functor.map_comp, Functor.map_comp, map_preimageApp,
    naturalityObjIso_hom]
  -- the components of `Γ` are morphisms between values of `φ ≫ β` and `φ' ≫ β`, which are values of
  -- `β` only after unfolding the composites, so associativity is applied by unification
  exact (Category.assoc _ _ _).trans <| h.trans <| (Category.assoc _ _ _).trans <|
    (congrArg ((β.app b).toFunctor.map ((φ.naturality f).hom.toNatTrans.app x) ≫ ·)
      h'.symm).trans (Category.assoc _ _ _).symm

end

variable (E) in
/-- **Postcomposition with a fully faithful strong transformation is fully faithful.** If the
components of `β : F ⟶ G` are fully faithful, then every modification `φ ≫ β ⟶ φ' ≫ β` is the
whiskering with `β` of a unique modification `φ ⟶ φ'`. -/
def fullyFaithfulPostcomp (hβ : ∀ a, (β.app a).toFunctor.FullyFaithful) :
    (postcomp E β).FullyFaithful where
  preimage {φ φ'} Γ :=
    { as :=
      { app a := NatTrans.toCatHom₂
          { app x := preimageApp hβ (φ := φ) (φ' := φ') Γ x
            naturality _ _ f := preimageApp_naturality hβ Γ f }
        naturality f := Cat.whiskerLeft_comp_eq_comp_whiskerRight _ _ _ _
          (preimageApp_comp_naturality hβ Γ f) } }
  map_preimage {φ φ'} Γ := by
    ext a x
    exact map_preimageApp hβ (φ := φ) (φ' := φ') Γ x
  preimage_map {φ φ'} Γ := by
    ext a x
    exact (hβ a).preimage_map _

end CategoryTheory.Pseudofunctor.StrongTrans
