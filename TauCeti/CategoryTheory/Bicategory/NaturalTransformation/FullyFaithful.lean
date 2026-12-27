/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Evaluation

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

section

variable {β} (hβ : ∀ a, (β.app a).toFunctor.FullyFaithful) {φ φ' : E ⟶ F} (Γ : φ ≫ β ⟶ φ' ≫ β)

/-- The preimage under `β` of the component at `a` of a modification `φ ≫ β ⟶ φ' ≫ β`. -/
-- The type is stated so that the components of `Γ`, which are morphisms between values of the
-- composites `φ ≫ β` and `φ' ≫ β`, are read as morphisms between values of `β`.
private def preimageApp (a : B) : (φ.app a).toFunctor ⟶ (φ'.app a).toFunctor :=
  ((hβ a).whiskeringRight (E.obj a)).preimage (Γ.as.app a).toNatTrans

private lemma map_preimageApp_app {a : B} (x : E.obj a) :
    (β.app a).toFunctor.map ((preimageApp hβ Γ a).app x) = (Γ.as.app a).toNatTrans.app x :=
  NatTrans.congr_app (((hβ a).whiskeringRight (E.obj a)).map_preimage _) x

private lemma preimageApp_comp_naturality {a b : B} (f : a ⟶ b) (x : E.obj a) :
    (preimageApp hβ Γ b).app ((E.map f).toFunctor.obj x) ≫ (φ'.naturalityObjIso f x).hom =
      (φ.naturalityObjIso f x).hom ≫
        (F.map f).toFunctor.map ((preimageApp hβ Γ a).app x) := by
  rw [naturalityObjIso_hom, naturalityObjIso_hom]
  -- after composition with the naturality isomorphism of `β` at `φ' x`, this is the compatibility
  -- of `Γ` with the naturality isomorphisms of `φ ≫ β` and `φ' ≫ β`
  refine (hβ b).map_injective
    ((cancel_mono (β.naturalityObjIso f ((φ'.app a).toFunctor.obj x)).hom).1 ?_)
  have h := app_comp_naturalityObjIso_hom Γ f x
  rw [naturalityObjIso_hom, naturalityObjIso_hom, comp_naturality_hom_app,
    comp_naturality_hom_app] at h
  have h' := β.naturalityObjIso_hom_naturality f ((preimageApp hβ Γ a).app x)
  rw [map_preimageApp_app, naturalityObjIso_hom, naturalityObjIso_hom] at h'
  rw [Functor.map_comp, Functor.map_comp, map_preimageApp_app, naturalityObjIso_hom]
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
  preimage Γ := homOfNatTrans (preimageApp hβ Γ) fun _ _ f x ↦ preimageApp_comp_naturality hβ Γ f x
  map_preimage {φ φ'} Γ := by
    ext a x
    exact (congrArg (β.app a).toFunctor.map
      (NatTrans.congr_app (homOfNatTrans_as_app _ _ a) x)).trans
        (map_preimageApp_app hβ (φ := φ) (φ' := φ') Γ x)
  preimage_map {φ φ'} Γ := by
    ext a x
    exact (NatTrans.congr_app (homOfNatTrans_as_app _ _ a) x).trans <|
      NatTrans.congr_app (((hβ a).whiskeringRight (E.obj a)).preimage_map _) x

end CategoryTheory.Pseudofunctor.StrongTrans
