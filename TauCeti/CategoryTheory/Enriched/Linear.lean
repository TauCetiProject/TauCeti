/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.SpanSingleton
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Basic
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.TensorMk
public import TauCeti.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic

/-!
# Linear categories enriched in modules

An ordinary linear category has modules of morphisms and bilinear composition. These give an
explicit enrichment in modules, with the original morphisms represented by maps from the tensor
unit. The constructions are explicit definitions rather than global instances, so they do not
replace an existing enrichment of the same category.
-/

public section

open CategoryTheory MonoidalCategory TensorProduct
open ModuleCat.MonoidalCategory (ofHom_apply_tensor ofHom_apply_tensorUnit)

universe u uC

namespace CategoryTheory.Linear

variable (R : Type u) [CommRing R] (C : Type uC) [Category.{u} C]
variable [Preadditive C] [Linear R C]

/-- Enrich a linear category in modules, using its ordinary morphism modules and composition. -/
@[expose, instance_reducible]
noncomputable def moduleCatEnrichedCategory : EnrichedCategory (ModuleCat.{u} R) C where
  Hom X Y := ModuleCat.of R (X ⟶ Y)
  id X := ModuleCat.ofHom (LinearMap.toSpanSingleton R (X ⟶ X) (𝟙 X))
  comp X Y Z := ModuleCat.ofHom (TensorProduct.lift (Linear.comp (S := R) X Y Z))
  id_comp X Y := by
    apply ModuleCat.hom_ext
    ext f
    simp only [CategoryTheory.comp_apply, CategoryTheory.id_apply]
    rw [ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
      ModuleCat.MonoidalCategory.whiskerRight_apply, ofHom_apply_tensor, ofHom_apply_tensorUnit]
    simp only [lift_comp_tmul, LinearMap.toSpanSingleton_apply_one, Category.id_comp]
  comp_id X Y := by
    apply ModuleCat.hom_ext
    ext f
    rw [← Category.assoc, CategoryTheory.comp_apply,
      TauCeti.ModuleCat.rightUnitor_inv_whiskerLeft_toSpanSingleton_apply
        (M := ModuleCat.of R (X ⟶ Y)) (N := ModuleCat.of R (Y ⟶ Y)) (𝟙 Y),
      ofHom_apply_tensor, lift_comp_tmul, Category.comp_id, CategoryTheory.id_apply]
  assoc W X Y Z := by
    apply ModuleCat.MonoidalCategory.tensor_ext₃
    intro f g h
    simp only [CategoryTheory.comp_apply]
    rw [ModuleCat.MonoidalCategory.associator_inv_apply,
      ModuleCat.MonoidalCategory.whiskerRight_apply,
      ModuleCat.MonoidalCategory.whiskerLeft_apply, ofHom_apply_tensor, ofHom_apply_tensor,
      ofHom_apply_tensor, ofHom_apply_tensor]
    simp only [lift_comp_tmul, Category.assoc]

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
  exact lift_comp_tmul (S := R) f g

/-- The module enrichment of a linear category recovers its original ordinary morphisms. -/
@[expose, instance_reducible]
noncomputable def moduleCatEnrichedOrdinaryCategory :
    EnrichedOrdinaryCategory (ModuleCat.{u} R) C where
  toEnrichedCategory := moduleCatEnrichedCategory R C
  homEquiv {X Y} :=
    (ModuleCat.homSelfLinearEquiv R (ModuleCat.of R (X ⟶ Y))).toEquiv.symm
  homEquiv_id X := by
    exact ModuleCat.homSelfLinearEquiv_symm_apply (S := R)
      (M := ModuleCat.of R (X ⟶ X)) (𝟙 X)
  homEquiv_comp := by
    intro X Y Z f g
    -- Restate the field through `eComp`'s definition and the bundled `homSelfLinearEquiv`, so its
    -- `symm_apply` lemma can be instantiated at the three hom modules below.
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
    -- Expand the composite on the scalar `1`, typed as an element of `R`, so the unitor and
    -- tensor application lemmas match.
    change (LinearMap.toSpanSingleton R (X ⟶ Z) (f ≫ g)) 1 =
      (ModuleCat.ofHom (TensorProduct.lift (Linear.comp (S := R) X Y Z)))
        ((ModuleCat.ofHom (LinearMap.toSpanSingleton R (X ⟶ Y) f) ⊗ₘ
          ModuleCat.ofHom (LinearMap.toSpanSingleton R (Y ⟶ Z) g))
            ((λ_ (𝟙_ (ModuleCat.{u} R))).inv (1 : R)))
    rw [ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, ofHom_apply_tensor, ofHom_apply_tensorUnit,
      ofHom_apply_tensorUnit]
    simp only [LinearMap.toSpanSingleton_apply_one, lift_comp_tmul]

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

/-- Enriched postcomposition is the ordinary linear postcomposition map. -/
theorem moduleCatEnrichedOrdinaryCategory_eHomWhiskerLeft (X : C) {Y Z : C}
    (g : Y ⟶ Z) :
    letI := moduleCatEnrichedOrdinaryCategory R C
    eHomWhiskerLeft (ModuleCat.{u} R) X g = ModuleCat.ofHom (Linear.rightComp R X g) := by
  let := moduleCatEnrichedOrdinaryCategory R C
  apply ModuleCat.hom_ext
  ext f
  -- The hom-object of this explicit enrichment is the ordinary morphism module.
  change X ⟶ Y at f
  rw [eHomWhiskerLeft, moduleCatEnrichedOrdinaryCategory_eHomEquiv, ← Category.assoc,
    CategoryTheory.comp_apply]
  -- Identify the hom objects and composition of the explicit module enrichment.
  change (ModuleCat.ofHom (TensorProduct.lift (Linear.comp (S := R) X Y Z)))
    (((ρ_ (ModuleCat.of R (X ⟶ Y))).inv ≫
      (ModuleCat.of R (X ⟶ Y) ◁ ModuleCat.ofHom
        (LinearMap.toSpanSingleton R (Y ⟶ Z) g))) f) = f ≫ g
  rw [TauCeti.ModuleCat.rightUnitor_inv_whiskerLeft_toSpanSingleton_apply
    (M := ModuleCat.of R (X ⟶ Y)) (N := ModuleCat.of R (Y ⟶ Z)) g]
  exact lift_comp_tmul (S := R) f g

/-- Enriched postcomposition evaluates as ordinary composition. -/
@[simp]
theorem moduleCatEnrichedOrdinaryCategory_eHomWhiskerLeft_hom_apply {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    letI := moduleCatEnrichedOrdinaryCategory R C
    (eHomWhiskerLeft (ModuleCat.{u} R) X g).hom f = f ≫ g := by
  rw [moduleCatEnrichedOrdinaryCategory_eHomWhiskerLeft, ModuleCat.hom_ofHom,
    Linear.rightComp_apply]

/-- Enriched precomposition is the ordinary linear precomposition map. -/
theorem moduleCatEnrichedOrdinaryCategory_eHomWhiskerRight {X Y : C} (f : X ⟶ Y)
    (Z : C) :
    letI := moduleCatEnrichedOrdinaryCategory R C
    eHomWhiskerRight (ModuleCat.{u} R) f Z = ModuleCat.ofHom (Linear.leftComp R Z f) := by
  let := moduleCatEnrichedOrdinaryCategory R C
  apply ModuleCat.hom_ext
  ext g
  -- The hom-object of this explicit enrichment is the ordinary morphism module.
  change Y ⟶ Z at g
  simp only [eHomWhiskerRight, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply, moduleCatEnrichedOrdinaryCategory_eHomEquiv,
    moduleCatEnrichedCategory_eComp_hom_tmul, ModuleCat.hom_ofHom]
  -- The span-singleton map evaluates at the unit as `(1 : R) • f`, and `leftComp` as `f ≫ g`.
  change ((1 : R) • f) ≫ g = f ≫ g
  rw [one_smul]

/-- Enriched precomposition evaluates as ordinary composition. -/
@[simp]
theorem moduleCatEnrichedOrdinaryCategory_eHomWhiskerRight_hom_apply {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    letI := moduleCatEnrichedOrdinaryCategory R C
    (eHomWhiskerRight (ModuleCat.{u} R) f Z).hom g = f ≫ g := by
  rw [moduleCatEnrichedOrdinaryCategory_eHomWhiskerRight, ModuleCat.hom_ofHom,
    Linear.leftComp_apply]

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
        apply ModuleCat.hom_ext
        apply LinearMap.ext_ring
        rw [ModuleCat.hom_comp, LinearMap.comp_apply,
          CategoryTheory.Linear.moduleCatEnrichedCategory_eId_hom,
          CategoryTheory.Linear.moduleCatEnrichedCategory_eId_hom, ModuleCat.ofHom_apply]
        simp only [one_smul, F.coe_mapLinearMap R, F.map_id]
      map_comp X Y Z := by
        apply ModuleCat.MonoidalCategory.tensor_ext
        intro f g
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
          ModuleCat.MonoidalCategory.tensorHom_tmul,
          CategoryTheory.Linear.moduleCatEnrichedCategory_eComp_hom_tmul]
        -- The bundled linear maps and concrete morphism coercions evaluate as `F.map`.
        change F.map (f ≫ g) = F.map f ≫ F.map g
        exact F.map_comp f g }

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
@[simp↓]
theorem moduleCatEnriched_map_hom_apply {X Y : C} (f : X ⟶ Y) :
    letI := CategoryTheory.Linear.moduleCatEnrichedOrdinaryCategory R C
    letI := CategoryTheory.Linear.moduleCatEnrichedOrdinaryCategory R D
    ((moduleCatEnriched R F).map X Y).hom f = F.map f := by
  exact F.mapLinearMap_apply R f

/-- Enrichment preserves the identity functor. -/
@[simp]
theorem moduleCatEnriched_id :
    letI := CategoryTheory.Linear.moduleCatEnrichedOrdinaryCategory R C
    moduleCatEnriched R (𝟭 C) = EnrichedFunctor.id (ModuleCat.{u} R) C := by
  let := CategoryTheory.Linear.moduleCatEnrichedOrdinaryCategory R C
  apply EnrichedFunctor.ext (ModuleCat.{u} R) (fun _ ↦ rfl)
  intro X Y
  -- `ModuleCat.ofHom` of the identity functor's `mapLinearMap` is definitionally the identity:
  -- both underlying linear maps send each morphism to itself.
  simp only [eqToHom_refl, Category.comp_id]

universe uE

/-- Enrichment preserves composition of linear functors. -/
@[simp]
theorem moduleCatEnriched_comp {E : Type uE} [Category.{u} E] [Preadditive E]
    [CategoryTheory.Linear R E] (G : D ⥤ E) [Functor.Additive G] [Functor.Linear R G] :
    let := CategoryTheory.Linear.moduleCatEnrichedOrdinaryCategory R C
    let := CategoryTheory.Linear.moduleCatEnrichedOrdinaryCategory R D
    let := CategoryTheory.Linear.moduleCatEnrichedOrdinaryCategory R E
    moduleCatEnriched R (F ⋙ G) =
      (moduleCatEnriched R F).comp (ModuleCat.{u} R) (moduleCatEnriched R G) := by
  let := CategoryTheory.Linear.moduleCatEnrichedOrdinaryCategory R C
  let := CategoryTheory.Linear.moduleCatEnrichedOrdinaryCategory R D
  let := CategoryTheory.Linear.moduleCatEnrichedOrdinaryCategory R E
  apply EnrichedFunctor.ext (ModuleCat.{u} R) (fun _ ↦ rfl)
  intro X Y
  -- `mapLinearMap` of the composite functor and the composite of the two `ModuleCat.ofHom`
  -- maps are definitionally equal: both send a morphism `f` to `G.map (F.map f)`.
  simp only [eqToHom_refl, Category.comp_id]

end CategoryTheory.Functor
