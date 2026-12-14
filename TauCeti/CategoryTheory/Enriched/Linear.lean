/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.SpanSingleton
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Linear categories enriched in modules

An ordinary linear category has modules of morphisms and bilinear composition. These give an
explicit enrichment in modules, with the original morphisms represented by maps from the tensor
unit. The constructions are explicit definitions rather than global instances, so they do not
replace an existing enrichment of the same category.
-/

public section

open CategoryTheory MonoidalCategory TensorProduct

universe u uC

namespace CategoryTheory.Linear

variable (R : Type u) [CommRing R] (C : Type uC) [Category.{u} C]
variable [Preadditive C] [Linear R C]

private theorem composition_tmul (X Y Z : C) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (TensorProduct.lift (Linear.comp (S := R) X Y Z)) (f ⊗ₜ[R] g) = f ≫ g := by
  rw [TensorProduct.lift.tmul]
  rfl

/-- Enrich a linear category in modules, using its ordinary morphism modules and composition. -/
@[expose, instance_reducible]
noncomputable def moduleCatEnrichedCategory : EnrichedCategory (ModuleCat.{u} R) C where
  Hom X Y := ModuleCat.of R (X ⟶ Y)
  id X := ModuleCat.ofHom (LinearMap.toSpanSingleton R (X ⟶ X) (𝟙 X))
  comp X Y Z := ModuleCat.ofHom (TensorProduct.lift (Linear.comp (S := R) X Y Z))
  id_comp X Y := by
    apply ModuleCat.hom_ext
    ext f
    change (ModuleCat.ofHom (TensorProduct.lift (Linear.comp (S := R) X X Y)))
      ((ModuleCat.ofHom (LinearMap.toSpanSingleton R (X ⟶ X) (𝟙 X)) ▷
        ModuleCat.of R (X ⟶ Y)) ((λ_ (ModuleCat.of R (X ⟶ Y))).inv f)) = f
    rw [ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
      ModuleCat.MonoidalCategory.whiskerRight_apply]
    change (TensorProduct.lift (Linear.comp (S := R) X X Y))
      ((LinearMap.toSpanSingleton R (X ⟶ X) (𝟙 X) 1) ⊗ₜ[R] f) = f
    simp only [LinearMap.toSpanSingleton_apply_one, composition_tmul, Category.id_comp]
  comp_id X Y := by
    apply ModuleCat.hom_ext
    ext f
    change (ModuleCat.ofHom (TensorProduct.lift (Linear.comp (S := R) X Y Y)))
      ((ModuleCat.of R (X ⟶ Y) ◁
        ModuleCat.ofHom (LinearMap.toSpanSingleton R (Y ⟶ Y) (𝟙 Y)))
          ((ρ_ (ModuleCat.of R (X ⟶ Y))).inv f)) = f
    rw [ModuleCat.MonoidalCategory.rightUnitor_inv_apply,
      ModuleCat.MonoidalCategory.whiskerLeft_apply]
    change (TensorProduct.lift (Linear.comp (S := R) X Y Y))
      (f ⊗ₜ[R] (LinearMap.toSpanSingleton R (Y ⟶ Y) (𝟙 Y) 1)) = f
    simp only [LinearMap.toSpanSingleton_apply_one, composition_tmul, Category.comp_id]
  assoc W X Y Z := by
    apply ModuleCat.MonoidalCategory.tensor_ext₃
    intro f g h
    change (ModuleCat.ofHom (TensorProduct.lift (Linear.comp (S := R) W Y Z)))
      ((ModuleCat.ofHom (TensorProduct.lift (Linear.comp (S := R) W X Y)) ▷
        ModuleCat.of R (Y ⟶ Z))
          ((α_ (ModuleCat.of R (W ⟶ X)) (ModuleCat.of R (X ⟶ Y))
            (ModuleCat.of R (Y ⟶ Z))).inv (f ⊗ₜ[R] (g ⊗ₜ[R] h)))) =
      (ModuleCat.ofHom (TensorProduct.lift (Linear.comp (S := R) W X Z)))
        ((ModuleCat.of R (W ⟶ X) ◁
          ModuleCat.ofHom (TensorProduct.lift (Linear.comp (S := R) X Y Z)))
            (f ⊗ₜ[R] (g ⊗ₜ[R] h)))
    rw [ModuleCat.MonoidalCategory.associator_inv_apply,
      ModuleCat.MonoidalCategory.whiskerRight_apply,
      ModuleCat.MonoidalCategory.whiskerLeft_apply]
    change (TensorProduct.lift (Linear.comp (S := R) W Y Z))
      ((TensorProduct.lift (Linear.comp (S := R) W X Y)) (f ⊗ₜ[R] g) ⊗ₜ[R] h) =
      (TensorProduct.lift (Linear.comp (S := R) W X Z))
        (f ⊗ₜ[R] (TensorProduct.lift (Linear.comp (S := R) X Y Z)) (g ⊗ₜ[R] h))
    simp only [composition_tmul, Category.assoc]

/-- The enriched hom-object is the ordinary morphism module. -/
@[simp]
theorem moduleCatEnrichedCategory_Hom (X Y : C) :
    letI := moduleCatEnrichedCategory R C
    (X ⟶[ModuleCat.{u} R] Y) = ModuleCat.of R (X ⟶ Y) := by
  rfl

/-- Enriched identity evaluates a scalar as the corresponding multiple of the identity. -/
@[simp]
theorem moduleCatEnrichedCategory_eId_hom (X : C) (r : R) :
    letI := moduleCatEnrichedCategory R C
    (eId (ModuleCat.{u} R) X).hom r = r • 𝟙 X := by
  rfl

/-- Enriched composition evaluates on pure tensors as ordinary composition. -/
@[simp]
theorem moduleCatEnrichedCategory_eComp_hom_tmul {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    letI := moduleCatEnrichedCategory R C
    (eComp (ModuleCat.{u} R) X Y Z).hom (f ⊗ₜ[R] g) = f ≫ g := by
  change (TensorProduct.lift (Linear.comp (S := R) X Y Z)) (f ⊗ₜ[R] g) = f ≫ g
  exact composition_tmul R C X Y Z f g

/-- The module enrichment of a linear category recovers its original ordinary morphisms. -/
@[expose, instance_reducible]
noncomputable def moduleCatEnrichedOrdinaryCategory :
    EnrichedOrdinaryCategory (ModuleCat.{u} R) C where
  toEnrichedCategory := moduleCatEnrichedCategory R C
  homEquiv {X Y} :=
    (ModuleCat.homSelfLinearEquiv R (ModuleCat.of R (X ⟶ Y))).toEquiv.symm
  homEquiv_id X := by
    change (ModuleCat.homSelfLinearEquiv R (ModuleCat.of R (X ⟶ X))).symm (𝟙 X) = _
    exact ModuleCat.homSelfLinearEquiv_symm_apply (S := R)
      (M := ModuleCat.of R (X ⟶ X)) (𝟙 X)
  homEquiv_comp := by
    intro X Y Z f g
    change (ModuleCat.homSelfLinearEquiv R (ModuleCat.of R (X ⟶ Z))).symm (f ≫ g) =
      (λ_ (𝟙_ (ModuleCat.{u} R))).inv ≫
        ((ModuleCat.homSelfLinearEquiv R (ModuleCat.of R (X ⟶ Y))).symm f ⊗ₘ
          (ModuleCat.homSelfLinearEquiv R (ModuleCat.of R (Y ⟶ Z))).symm g) ≫
        ModuleCat.ofHom (TensorProduct.lift (Linear.comp (S := R) X Y Z))
    rw [ModuleCat.homSelfLinearEquiv_symm_apply (S := R)
      (M := ModuleCat.of R (X ⟶ Z)) (f ≫ g),
      ModuleCat.homSelfLinearEquiv_symm_apply (S := R)
        (M := ModuleCat.of R (X ⟶ Y)) f,
      ModuleCat.homSelfLinearEquiv_symm_apply (S := R)
        (M := ModuleCat.of R (Y ⟶ Z)) g]
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change (LinearMap.toSpanSingleton R (X ⟶ Z) (f ≫ g)) 1 =
      (ModuleCat.ofHom (TensorProduct.lift (Linear.comp (S := R) X Y Z)))
        ((ModuleCat.ofHom (LinearMap.toSpanSingleton R (X ⟶ Y) f) ⊗ₘ
          ModuleCat.ofHom (LinearMap.toSpanSingleton R (Y ⟶ Z) g))
            ((λ_ (𝟙_ (ModuleCat.{u} R))).inv (1 : R)))
    rw [ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul]
    change (LinearMap.toSpanSingleton R (X ⟶ Z) (f ≫ g)) 1 =
      (TensorProduct.lift (Linear.comp (S := R) X Y Z))
        ((LinearMap.toSpanSingleton R (X ⟶ Y) f) 1 ⊗ₜ[R]
          (LinearMap.toSpanSingleton R (Y ⟶ Z) g) 1)
    simp only [LinearMap.toSpanSingleton_apply_one, TensorProduct.lift.tmul]
    rfl

/-- The ordinary-to-enriched hom equivalence sends a morphism to its span-singleton map. -/
@[simp]
theorem moduleCatEnrichedOrdinaryCategory_eHomEquiv {X Y : C} (f : X ⟶ Y) :
    letI := moduleCatEnrichedOrdinaryCategory R C
    eHomEquiv (ModuleCat.{u} R) f =
      ModuleCat.ofHom (LinearMap.toSpanSingleton R (X ⟶ Y) f) := by
  exact ModuleCat.homSelfLinearEquiv_symm_apply (S := R)
    (M := ModuleCat.of R (X ⟶ Y)) f

/-- The enriched-to-ordinary hom equivalence evaluates a generalized element at one. -/
@[simp]
theorem moduleCatEnrichedOrdinaryCategory_eHomEquiv_symm {X Y : C} :
    letI := moduleCatEnrichedOrdinaryCategory R C
    ∀ (g : 𝟙_ (ModuleCat.{u} R) ⟶ (X ⟶[ModuleCat.{u} R] Y)),
      (eHomEquiv (ModuleCat.{u} R)).symm g = g.hom 1 := by
  intro g
  exact ModuleCat.homSelfLinearEquiv_apply (S := R)
    (M := ModuleCat.of R (X ⟶ Y)) g

end CategoryTheory.Linear

universe uD

namespace CategoryTheory.Functor

variable (R : Type u) [CommRing R] {C : Type uC} {D : Type uD}
variable [Category.{u} C] [Category.{u} D] [Preadditive C] [Preadditive D]
variable [CategoryTheory.Linear R C] [CategoryTheory.Linear R D]

/-- An ordinary linear functor induces a functor between the explicit module enrichments. -/
@[expose, implicit_reducible]
noncomputable def moduleCatEnriched (F : C ⥤ D) [Functor.Additive F]
    [Functor.Linear R F] :
    letI := CategoryTheory.Linear.moduleCatEnrichedOrdinaryCategory R C
    letI := CategoryTheory.Linear.moduleCatEnrichedOrdinaryCategory R D
    EnrichedFunctor (ModuleCat.{u} R) C D := by
  letI := CategoryTheory.Linear.moduleCatEnrichedOrdinaryCategory R C
  letI := CategoryTheory.Linear.moduleCatEnrichedOrdinaryCategory R D
  exact
    { obj := F.obj
      map X Y := ModuleCat.ofHom (F.mapLinearMap R)
      map_id X := by
        change ModuleCat.ofHom (LinearMap.toSpanSingleton R (X ⟶ X) (𝟙 X)) ≫
          ModuleCat.ofHom (F.mapLinearMap R) =
            ModuleCat.ofHom (LinearMap.toSpanSingleton R
              (F.obj X ⟶ F.obj X) (𝟙 (F.obj X)))
        apply ModuleCat.hom_ext
        apply LinearMap.ext_ring
        simp [Functor.mapLinearMap]
      map_comp X Y Z := by
        change ModuleCat.ofHom (TensorProduct.lift (CategoryTheory.Linear.comp
          (S := R) X Y Z)) ≫ ModuleCat.ofHom (F.mapLinearMap R) =
            (ModuleCat.ofHom (F.mapLinearMap R) ⊗ₘ
              ModuleCat.ofHom (F.mapLinearMap R)) ≫
                ModuleCat.ofHom (TensorProduct.lift (CategoryTheory.Linear.comp
                  (S := R) (F.obj X) (F.obj Y) (F.obj Z)))
        apply ModuleCat.hom_ext
        apply TensorProduct.ext'
        intro f g
        change F.map ((TensorProduct.lift (CategoryTheory.Linear.comp
          (S := R) X Y Z)) (f ⊗ₜ[R] g)) =
          (ModuleCat.ofHom (TensorProduct.lift (CategoryTheory.Linear.comp
            (S := R) (F.obj X) (F.obj Y) (F.obj Z))))
              ((ModuleCat.ofHom (F.mapLinearMap R) ⊗ₘ
                ModuleCat.ofHom (F.mapLinearMap R)) (f ⊗ₜ[R] g))
        rw [ModuleCat.MonoidalCategory.tensorHom_tmul]
        change F.map ((TensorProduct.lift (CategoryTheory.Linear.comp
          (S := R) X Y Z)) (f ⊗ₜ[R] g)) =
            (TensorProduct.lift (CategoryTheory.Linear.comp
              (S := R) (F.obj X) (F.obj Y) (F.obj Z))) (F.map f ⊗ₜ[R] F.map g)
        simp only [CategoryTheory.Linear.composition_tmul, F.map_comp] }

variable (F : C ⥤ D) [Functor.Additive F] [Functor.Linear R F]

/-- The enriched functor has the same object map as the ordinary functor. -/
@[simp]
theorem moduleCatEnriched_obj (X : C) :
    letI := CategoryTheory.Linear.moduleCatEnrichedOrdinaryCategory R C
    letI := CategoryTheory.Linear.moduleCatEnrichedOrdinaryCategory R D
    (moduleCatEnriched R F).obj X = F.obj X := by
  rfl

/-- The enriched hom map is the existing linear map induced by the ordinary functor. -/
@[simp]
theorem moduleCatEnriched_map (X Y : C) :
    letI := CategoryTheory.Linear.moduleCatEnrichedOrdinaryCategory R C
    letI := CategoryTheory.Linear.moduleCatEnrichedOrdinaryCategory R D
    (moduleCatEnriched R F).map X Y = ModuleCat.ofHom (F.mapLinearMap R) := (rfl)

/-- The enriched hom map evaluates as the ordinary functor map. -/
theorem moduleCatEnriched_map_hom_apply {X Y : C} (f : X ⟶ Y) :
    letI := CategoryTheory.Linear.moduleCatEnrichedOrdinaryCategory R C
    letI := CategoryTheory.Linear.moduleCatEnrichedOrdinaryCategory R D
    ((moduleCatEnriched R F).map X Y).hom f = F.map f := by
  change (F.mapLinearMap R) f = F.map f
  exact F.mapLinearMap_apply R f

end CategoryTheory.Functor
