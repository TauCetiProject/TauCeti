/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.Subcanonical

/-! # A representability criterion on a subcanonical site

A pointwise injective and locally surjective map from a representable presheaf to a sheaf
identifies the sheaf with that representable presheaf.
-/

public section

open Opposite

namespace CategoryTheory.GrothendieckTopology

universe w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} [J.Subcanonical]
  {F : Cᵒᵖ ⥤ Type (max v w)}

private def classifyingSheafHom (hF : Presheaf.IsSheaf J F) {Y : C}
    (φ : CategoryTheory.uliftYoneda.{w}.obj Y ⟶ F) :
    J.uliftYoneda.{w}.obj Y ⟶ (⟨F, hF⟩ : Sheaf J (Type (max v w))) := ⟨φ⟩

private noncomputable def classifyingIso (hF : Presheaf.IsSheaf J F) {Y : C}
    (φ : CategoryTheory.uliftYoneda.{w}.obj Y ⟶ F)
    (hinj : ∀ T : C, Function.Injective (φ.app (op T)))
    (hsurj : Presheaf.IsLocallySurjective J φ) : CategoryTheory.uliftYoneda.{w}.obj Y ≅ F := by
  haveI : IsIso (classifyingSheafHom hF φ) :=
    (Sheaf.isLocallyBijective_iff_isIso _).mp
      ⟨Presheaf.isLocallyInjective_of_injective _ _ (fun T ↦ hinj T.unop), hsurj⟩
  exact (sheafToPresheaf J (Type (max v w))).mapIso (asIso (classifyingSheafHom hF φ))

/-- A pointwise injective, locally surjective map from a representable presheaf represents the
target sheaf. -/
noncomputable def representableByOfInjectiveOfIsLocallySurjective (hF : Presheaf.IsSheaf J F)
    {Y : C} (φ : CategoryTheory.uliftYoneda.{w}.obj Y ⟶ F)
    (hinj : ∀ T : C, Function.Injective (φ.app (op T)))
    (hsurj : Presheaf.IsLocallySurjective J φ) : F.RepresentableBy Y :=
  (Functor.RepresentableBy.equivUliftYonedaIso.{w} F Y).symm (classifyingIso hF φ hinj hsurj)

/-- The representing equivalence evaluates the given classifying map. -/
theorem representableByOfInjectiveOfIsLocallySurjective_homEquiv (hF : Presheaf.IsSheaf J F)
    {Y T : C} (φ : CategoryTheory.uliftYoneda.{w}.obj Y ⟶ F)
    (hinj : ∀ T : C, Function.Injective (φ.app (op T)))
    (hsurj : Presheaf.IsLocallySurjective J φ) (g : T ⟶ Y) :
    (representableByOfInjectiveOfIsLocallySurjective hF φ hinj hsurj).homEquiv g =
      φ.app (op T) ⟨g⟩ := by
  rw [representableByOfInjectiveOfIsLocallySurjective,
    Functor.RepresentableBy.equivUliftYonedaIso_symm_apply_homEquiv]
  have h : (classifyingIso hF φ hinj hsurj).hom = φ := by
    unfold classifyingIso
    rw [Functor.mapIso_hom, asIso_hom]
    -- The sheaf morphism has underlying natural transformation `φ`.
    rfl
  exact congrArg (fun η : CategoryTheory.uliftYoneda.{w}.obj Y ⟶ F ↦ η.app (op T) ⟨g⟩) h

end CategoryTheory.GrothendieckTopology
