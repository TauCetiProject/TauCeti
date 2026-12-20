/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Abelian.FiniteGenerator
public import TauCeti.CategoryTheory.Preadditive.Projectivization.Basic
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.CategoryTheory.Limits.FullSubcategory

/-!
# Finite modules over the endomorphisms of a projective generator

The Hom functor of a finite projective generator takes values in finitely generated modules.
If its opposite endomorphism ring is Noetherian, every finitely generated module is in its
essential image: a finite free presentation lifts to a cokernel in the original category.
-/

public section

open CategoryTheory Limits Projective

namespace TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

attribute [local instance] Abelian.hasFiniteBiproducts

variable (G : C) [Projective G]
  (hgen : ∀ X : C, ∃ (n : ℕ) (p : (⨁ fun _ : Fin n ↦ G) ⟶ X), Epi p)

include hgen in
/-- The Hom module of every object is finitely generated over the opposite endomorphism ring. -/
theorem finite_preadditiveCoyonedaObj_obj (X : C) :
    Module.Finite (End G)ᵐᵒᵖ ((preadditiveCoyonedaObj G).obj X) := by
  obtain ⟨n, p, hp⟩ := hgen X
  let _ := hp
  let _ := (projective_iff_preservesEpimorphisms_preadditiveCoyonedaObj G).mp inferInstance
  have : Module.Finite (End G)ᵐᵒᵖ
      ((preadditiveCoyonedaObj G).obj (⨁ fun _ : Fin n ↦ G)) :=
    Module.Finite.equiv (preadditiveCoyonedaObjBiproductIso G n).toLinearEquiv.symm
  exact Module.Finite.of_surjective ((preadditiveCoyonedaObj G).map p).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)

/-- The Hom functor of a finite projective generator, valued in finitely generated modules. -/
noncomputable def finiteGeneratorModuleFunctor : C ⥤ FGModuleCat.{v} (End G)ᵐᵒᵖ :=
  (ModuleCat.isFG (End G)ᵐᵒᵖ).lift (preadditiveCoyonedaObj G)
    (fun X ↦ (ModuleCat.isFG_iff _).mpr (finite_preadditiveCoyonedaObj_obj G hgen X))

/-- Forgetting finite generation recovers the Hom module of the object. -/
@[simp]
theorem finiteGeneratorModuleFunctor_obj_obj (X : C) :
    ((finiteGeneratorModuleFunctor G hgen).obj X).obj =
      (preadditiveCoyonedaObj G).obj X := by
  simp [finiteGeneratorModuleFunctor]

/-- The lifted functor acts by postcomposition after identifying its Hom modules. -/
theorem finiteGeneratorModuleFunctor_map_hom {X Y : C} (f : X ⟶ Y) :
    ((finiteGeneratorModuleFunctor G hgen).map f).hom ≫
        eqToHom (finiteGeneratorModuleFunctor_obj_obj G hgen Y) =
      eqToHom (finiteGeneratorModuleFunctor_obj_obj G hgen X) ≫
        (preadditiveCoyonedaObj G).map f := by
  -- Expose the lifted objects before reducing their identity transports.
  unfold finiteGeneratorModuleFunctor
  erw [eqToHom_refl, Category.comp_id]

/-- Forgetting finite generation identifies the lifted functor with the original Hom functor. -/
noncomputable def finiteGeneratorModuleFunctorCompιIso :
    finiteGeneratorModuleFunctor G hgen ⋙ (ModuleCat.isFG (End G)ᵐᵒᵖ).ι ≅
      preadditiveCoyonedaObj G := by
  unfold finiteGeneratorModuleFunctor
  exact (ModuleCat.isFG (End G)ᵐᵒᵖ).liftCompιIso _ _

/-- The finite-module Hom functor is fully faithful. -/
noncomputable def fullyFaithfulFiniteGeneratorModuleFunctor :
    (finiteGeneratorModuleFunctor G hgen).FullyFaithful := by
  let h := fullyFaithfulPreadditiveCoyonedaObjOfFiniteGenerator G hgen
  let _ := h.full
  let _ := h.faithful
  unfold finiteGeneratorModuleFunctor
  exact .ofFullyFaithful _

include hgen in
/-- Over a Noetherian endomorphism ring, every finite module is represented by an object. -/
theorem isFG_le_essImage_preadditiveCoyonedaObj [IsNoetherianRing (End G)ᵐᵒᵖ] :
    ModuleCat.isFG (End G)ᵐᵒᵖ ≤ (preadditiveCoyonedaObj G).essImage := by
  intro N hN
  let _ : Module.Finite (End G)ᵐᵒᵖ N := hN
  let _ := Module.finitePresentation_of_finite (End G)ᵐᵒᵖ N
  let h := fullyFaithfulPreadditiveCoyonedaObjOfFiniteGenerator G hgen
  let _ := h.full
  let _ := h.faithful
  obtain ⟨n, m, f, g, hf, hg⟩ := Module.FinitePresentation.exists_fin' (End G)ᵐᵒᵖ N
  have hfree (n : ℕ) : (preadditiveCoyonedaObj G).essImage
      (ModuleCat.of (End G)ᵐᵒᵖ (Fin n → (End G)ᵐᵒᵖ)) :=
    ⟨⨁ fun _ : Fin n ↦ G, ⟨preadditiveCoyonedaObjBiproductIso G n⟩⟩
  have hker : LinearMap.range g = LinearMap.ker f := (LinearMap.exact_iff.mp hg).symm
  let e : cokernel (ModuleCat.ofHom g) ≅ N :=
    ModuleCat.cokernelIsoRangeQuotient (ModuleCat.ofHom g) ≪≫
      (Submodule.quotEquivOfEq _ _ hker ≪≫ₗ
        LinearMap.quotKerEquivOfSurjective f hf).toModuleIso
  apply (preadditiveCoyonedaObj G).essImage.prop_of_iso e
  apply (preadditiveCoyonedaObj G).essImage.prop_colimit (parallelPair (ModuleCat.ofHom g) 0)
  rintro (_ | _) <;> exact hfree _

/-- The finite-generator Hom functor is an equivalence over a Noetherian endomorphism ring. -/
noncomputable def finiteGeneratorModuleEquivalence [IsNoetherianRing (End G)ᵐᵒᵖ] :
    C ≌ FGModuleCat.{v} (End G)ᵐᵒᵖ := by
  let h := fullyFaithfulFiniteGeneratorModuleFunctor G hgen
  let _ := h.full
  let _ := h.faithful
  let _ : (finiteGeneratorModuleFunctor G hgen).EssSurj :=
    { mem_essImage := fun N ↦ by
        obtain ⟨X, ⟨e⟩⟩ := isFG_le_essImage_preadditiveCoyonedaObj G hgen N.obj N.property
        exact ⟨X, ⟨(ModuleCat.isFG (End G)ᵐᵒᵖ).isoMk e⟩⟩ }
  let _ : (finiteGeneratorModuleFunctor G hgen).IsEquivalence := { }
  exact (finiteGeneratorModuleFunctor G hgen).asEquivalence

/-- The module equivalence uses the finite-generator Hom functor as its forward functor. -/
@[simp]
theorem finiteGeneratorModuleEquivalence_functor [IsNoetherianRing (End G)ᵐᵒᵖ] :
    (finiteGeneratorModuleEquivalence G hgen).functor = finiteGeneratorModuleFunctor G hgen := by
  simp [finiteGeneratorModuleEquivalence]

end TauCeti
