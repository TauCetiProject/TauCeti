/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialCategory.HomEquiv
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Composition

/-!
# The simplicial category of simplicial sets over a base

The simplicial set of maps over `S` from `X` to `Y` is the relative function complex
`ihomOver Y.hom X.hom`. These complexes enrich the slice category `Over S`.
Forgetting the structure map and taking the fibre at any vertex of `S` are simplicial
functors to simplicial sets.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed SimplicialCategory Simplicial

universe u

namespace SSet

variable {S : SSet.{u}}

namespace ihomOver

noncomputable instance enrichedCategoryOver (S : SSet.{u}) :
    EnrichedCategory SSet.{u} (Over S) where
  Hom X Y := ihomOver Y.hom X.hom
  id X := id X.hom
  comp X Y Z := comp X.hom Y.hom Z.hom
  id_comp X Y := id_comp X.hom Y.hom
  comp_id X Y := comp_id X.hom Y.hom
  assoc W X Y Z := assoc W.hom X.hom Y.hom Z.hom

end ihomOver

end SSet

namespace CategoryTheory.Over

open SSet SSet.ihomOver

variable {S : SSet.{u}}

/-- Slice maps correspond to global elements of the relative function complex. -/
noncomputable def globalElementEquiv (X Y : Over S) :
    (X ⟶ Y) ≃ (𝟙_ SSet.{u} ⟶ (ihomOver Y.hom X.hom : SSet)) :=
  let arrows : (X ⟶ Y) ≃ {g : X.left ⟶ Y.left // g ≫ Y.hom = X.hom} :=
    { toFun f := ⟨f.left, f.w⟩
      invFun f := Over.homMk f.val f.property
      left_inv _ := Over.homMk_eta _ _
      right_inv _ := Subtype.ext rfl }
  arrows.trans (obj₀Equiv.symm.trans (unitHomEquiv _).symm)

private lemma globalElement_ι {X Y : Over S} (f : X ⟶ Y) :
    globalElementEquiv X Y f ≫ (ihomOver Y.hom X.hom).ι = eHomEquiv SSet f.left := by
  dsimp only [globalElementEquiv, Equiv.trans_apply]
  apply (unitHomEquiv _).injective
  rw [unitHomEquiv_comp, Equiv.apply_symm_apply]
  exact (obj₀Equiv_symm_apply_coe (p := Y.hom) (f := X.hom) ⟨f.left, f.w⟩).trans
    (ihomObj₀Equiv_symm_eq_unitHomEquiv f.left)

/-- The slice identity restricts the identity on the underlying simplicial set. -/
@[reassoc (attr := simp)]
lemma eId_ι (X : Over S) :
    eId SSet X ≫ (ihomOver X.hom X.hom).ι = eId SSet X.left := by
  rw [eId_eq_id]
  exact id_ι X.hom

/-- Composition in the slice is the restriction of composition of simplicial maps. -/
@[reassoc (attr := simp)]
lemma eComp_ι (X Y Z : Over S) :
    eComp SSet X Y Z ≫ (ihomOver Z.hom X.hom).ι =
      ((ihomOver Y.hom X.hom).ι ⊗ₘ (ihomOver Z.hom Y.hom).ι) ≫
        eComp SSet X.left Y.left Z.left := by
  rw [eComp_eq_comp]
  exact comp_ι _ _ _

noncomputable instance simplicialCategoryOver (S : SSet.{u}) : SimplicialCategory (Over S) where
  homEquiv {X Y} := globalElementEquiv X Y
  homEquiv_id X := by
    rw [← cancel_mono (ihomOver X.hom X.hom).ι]
    refine (globalElement_ι (𝟙 X)).trans ?_
    rw [Over.id_left, eHomEquiv_id, eId_ι]
  homEquiv_comp {X Y Z} f g := by
    rw [← cancel_mono (ihomOver Z.hom X.hom).ι, Category.assoc, Category.assoc, eComp_ι]
    refine (globalElement_ι (f ≫ g)).trans ?_
    rw [Over.comp_left, eHomEquiv_comp]
    -- The enriched hom in the slice reduces to the relative function complex
    -- when matching the two tensor factors with their inclusions.
    erw [tensorHom_comp_tensorHom_assoc, globalElement_ι f, globalElement_ι g]
    rfl

/-- By construction, the enriched arrow is the global element of the relative
function complex determined by the underlying map and its commuting triangle. -/
lemma Hom.eHomEquiv_eq_unitHomEquiv_symm {X Y : Over S} (f : X ⟶ Y) :
    eHomEquiv SSet f = (unitHomEquiv _).symm
      ((obj₀Equiv (p := Y.hom) (f := X.hom)).symm ⟨f.left, f.w⟩) := (rfl)

/-- The mapping spaces of the slice are relative function complexes. -/
lemma sHom_eq (X Y : Over S) : sHom X Y = (ihomOver Y.hom X.hom : SSet) := rfl

/-- On the relative function complex the vertex of a slice arrow is obtained
by applying the inverse vertex equivalence to its underlying commuting triangle. -/
lemma Hom.homEquiv'_eq_obj₀Equiv_symm {X Y : Over S} (f : X ⟶ Y) :
    homEquiv' X Y f = (obj₀Equiv (p := Y.hom) (f := X.hom)).symm ⟨f.left, f.w⟩ := by
  rw [homEquiv'_apply, Hom.eHomEquiv_eq_unitHomEquiv_symm]
  exact (unitHomEquiv _).apply_symm_apply _

/-- The vertex in the mapping space associated to a morphism in the slice is its underlying
map of simplicial sets, equipped with the commuting triangle. -/
@[simp]
lemma Hom.obj₀Equiv_homEquiv' {X Y : Over S} (f : X ⟶ Y) :
    dsimp% obj₀Equiv (p := Y.hom) (f := X.hom) (homEquiv' X Y f) = ⟨f.left, f.w⟩ := by
  rw [Hom.homEquiv'_eq_obj₀Equiv_symm, Equiv.apply_symm_apply]

/-- The slice arrow represented by a vertex has the corresponding underlying map. -/
@[simp]
lemma homEquiv'_symm_left {X Y : Over S} (v : (ihomOver Y.hom X.hom : SSet) _⦋0⦌) :
    ((homEquiv' X Y).symm v).left = (obj₀Equiv (p := Y.hom) (f := X.hom) v).val := by
  obtain ⟨f, rfl⟩ := (homEquiv' X Y).surjective v
  simp

/-- Forgetting the map to `S` includes the relative function complexes into the absolute ones. -/
noncomputable def enrichedForget (S : SSet.{u}) : EnrichedFunctor SSet (Over S) SSet.{u} where
  obj X := X.left
  map X Y := (ihomOver Y.hom X.hom).ι
  map_id X := eId_ι X
  map_comp X Y Z := eComp_ι X Y Z

/-- Forgetting the structure map on objects. -/
@[simp]
lemma enrichedForget_obj (S : SSet.{u}) (X : Over S) :
    (enrichedForget S).obj X = X.left := (rfl)

/-- Forgetting the structure map on mapping spaces, after identifying the target objects. -/
@[simp]
lemma enrichedForget_map (S : SSet.{u}) (X Y : Over S) :
    (enrichedForget S).map X Y ≫
      eqToHom (by rw [enrichedForget_obj, enrichedForget_obj]; rfl) =
        (ihomOver Y.hom X.hom).ι := by
  -- Inside this module the object projection reduces, so transport is the identity.
  exact Category.comp_id _

/-- The simplicial forgetful functor acts on arrows by the ordinary forgetful functor. -/
@[reassoc (attr := simp)]
lemma Hom.eHomEquiv_enrichedForget_map {X Y : Over S} (f : X ⟶ Y) :
    eHomEquiv SSet f ≫ (ihomOver Y.hom X.hom).ι = eHomEquiv SSet f.left := by
  exact globalElement_ι f

/-- Taking fibres at a vertex of the base is a simplicial functor. -/
noncomputable def fiberFunctor (s : S _⦋0⦌) : EnrichedFunctor SSet (Over S) SSet.{u} where
  obj X := fiber X.hom s
  map X Y := evalFiber X.hom Y.hom s
  map_id X := id_evalFiber X.hom s
  map_comp X Y Z := by
    rw [eComp_eq_comp]
    exact comp_evalFiber X.hom Y.hom Z.hom s

/-- Fibre evaluation on objects. -/
@[simp]
lemma fiberFunctor_obj (s : S _⦋0⦌) (X : Over S) :
    (fiberFunctor s).obj X = (fiber X.hom s : SSet) := (rfl)

/-- Fibre evaluation on mapping spaces, after identifying the target objects. -/
@[simp]
lemma fiberFunctor_map (s : S _⦋0⦌) (X Y : Over S) :
    (fiberFunctor s).map X Y ≫
      eqToHom (by rw [fiberFunctor_obj, fiberFunctor_obj]; rfl) = evalFiber X.hom Y.hom s := by
  -- Inside this module the object projection reduces, so transport is the identity.
  exact Category.comp_id _

/-- On arrows the simplicial fibre functor gives the usual restriction to fibres. -/
@[reassoc (attr := simp)]
lemma Hom.eHomEquiv_fiberFunctor_map {X Y : Over S} (f : X ⟶ Y) (s : S _⦋0⦌) :
    eHomEquiv SSet f ≫ evalFiber X.hom Y.hom s =
      eHomEquiv SSet (fiber.map f.left f.w s) := by
  apply (unitHomEquiv _).injective
  rw [unitHomEquiv_comp]
  apply (ihomObj₀Equiv _ _).injective
  rw [eHomEquiv_eq_curry', ← homEquiv'_apply]
  rw [ihomObj₀Equiv_evalFiber_app, Hom.obj₀Equiv_homEquiv', ihomObj₀Equiv_unitHomEquiv,
    uncurry'_curry']

end CategoryTheory.Over
