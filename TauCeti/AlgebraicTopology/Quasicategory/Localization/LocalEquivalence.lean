/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.ReflectiveLocalization
public import TauCeti.AlgebraicTopology.Quasicategory.Localization.LocalObjects
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.CategoricalEquivalence

/-!
# Reflective localization as the full subquasicategory of local objects

The right adjoint to a localization factors through the full subquasicategory
of local objects. This factor is a categorical equivalence, with inverse the
restriction of the localization functor.
-/

public section

open CategoryTheory SSet Simplicial

universe u

namespace CategoryTheory.Bicategory.Adjunction

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)
  {W : Set (C.obj _⦋1⦌)} (h : IsLocalization F.hom W)

include adj h in
/-- Invertibility of the unit over an arbitrary diagram is detected by
locality of all its values. -/
theorem isIso_whiskerLeft_unit_iff {K : QCat.{u}} (k : K ⟶ C) :
    IsIso (Bicategory.whiskerLeft k adj.unit) ↔
      ∀ x : K.obj _⦋0⦌, IsLocalObject W (k.hom.app _ x) := by
  have := adj.isFullyFaithful_right_of_isLocalization h
  obtain ⟨H, hH⟩ := Homotopy.homotopyClass₂_surjective adj.unit
  erw [← hH, ← H.homotopyClass₂_precomp, Homotopy.isIso_homotopyClass₂_iff_forall]
  have he (y : C.obj _⦋0⦌) : adj.mapHomotopyCategory.unit.app (HomotopyCategory.mk y) =
      HomotopyCategory.homMk (H.component y) := by
    erw [mapHomotopyCategory_unit, ← hH, NatTrans.comp_app, NatTrans.comp_app,
      eqToHom_app, eqToHom_app]
    exact (congrArg (fun t ↦ _ ≫ t ≫ _)
      (H.homotopyCategoryMap₂_homotopyClass₂_app y)).trans
        ((Category.id_comp _).trans (Category.comp_id _))
  apply forall_congr'
  intro x
  erw [Homotopy.component_precomp, h.isLocalObject_iff, adj.isLocalObject_iff_isIso_unit,
    he, Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
  rfl

include adj h in
/-- The right adjoint takes values in the full subquasicategory of local objects. -/
theorem range_le_localObjects : Subcomplex.range G.hom ≤ localObjects W := by
  apply (range_le_fullEnhancedSubcategory_iff _ _).2
  exact fun d ↦ (h.isLocalObject_iff _).2 (adj.isLocalObject_right d)


end CategoryTheory.Bicategory.Adjunction

namespace SSet.QCat

variable {C : QCat.{u}}

/-- The local objects bundled as a quasicategory. -/
abbrev locals (W : Set (C.obj _⦋1⦌)) : QCat.{u} :=
  ⟨localObjects W, inferInstance⟩

/-- The inclusion of local objects. -/
abbrev localIncl (W : Set (C.obj _⦋1⦌)) : locals (C := C) W ⟶ C :=
  ObjectProperty.homMk (localObjects W).ι

end SSet.QCat

namespace CategoryTheory.Bicategory.Adjunction

open SSet.QCat

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)
  {W : Set (C.obj _⦋1⦌)} (h : IsLocalization F.hom W)

/-- The right adjoint with codomain restricted to local objects. -/
noncomputable def localLift : D ⟶ locals (C := C) W :=
  ObjectProperty.homMk (Subcomplex.lift G.hom (adj.range_le_localObjects h))

@[simp]
theorem localLift_localIncl : adj.localLift h ≫ localIncl W = G := by
  ext1
  exact Subcomplex.lift_ι G.hom (adj.range_le_localObjects h)

private lemma localLift_unit :
    Nonempty (𝟙 (locals (C := C) W) ≅ (localIncl W ≫ F) ≫ adj.localLift h) := by
  let i : locals (C := C) W ⟶ C := localIncl W
  have hi := (adj.isIso_whiskerLeft_unit_iff h i).2 (fun x ↦
    (mem_localObjects_obj_zero_iff _).1 x.property)
  have e₀ : 𝟙 (locals (C := C) W) ≫ i = i ≫ 𝟙 C := by ext1; rfl
  have e₁ : ((i ≫ F) ≫ adj.localLift h) ≫ i = i ≫ F ≫ G := by
    have he : ((i ≫ F) ≫ adj.localLift h) ≫ i = i ≫ F ≫ adj.localLift h ≫ i := by ext1; rfl
    rw [he, show adj.localLift h ≫ i = G from adj.localLift_localIncl h]
  exact nonempty_iso_of_comp_fullEnhancedSubcategory_ι
    (eqToIso e₀ ≪≫ asIso (Bicategory.whiskerLeft i adj.unit) ≪≫ eqToIso e₁.symm)

/-- The restriction of the localization is an equivalence of quasicategories,
with inverse given by the restricted right adjoint. -/
noncomputable def localEquivalence : Bicategory.Equivalence (locals (C := C) W) D := by
  have := adj.isFullyFaithful_right_of_isLocalization h
  have := adj.isIso_counit_of_isFullyFaithful
  have e : adj.localLift h ≫ localIncl W ≫ F = G ≫ F := by
    have h₀ : adj.localLift h ≫ localIncl W ≫ F = (adj.localLift h ≫ localIncl W) ≫ F := by
      ext1
      rfl
    rw [h₀, adj.localLift_localIncl h]
  exact .mkOfAdjointifyCounit (adj.localLift_unit h).some (eqToIso e ≪≫ asIso adj.counit)

@[simp]
theorem localEquivalence_hom : (adj.localEquivalence h).hom = localIncl W ≫ F := (rfl)

@[simp]
theorem localEquivalence_inv : (adj.localEquivalence h).inv = adj.localLift h := (rfl)

end CategoryTheory.Bicategory.Adjunction
