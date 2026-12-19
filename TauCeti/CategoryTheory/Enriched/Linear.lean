/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.SpanSingleton
public import TauCeti.CategoryTheory.Linear.Basic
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

omit [Preadditive C] [Linear R C] in
/-- `ModuleCat.ofHom` of a map out of a tensor product evaluates on pure tensors. -/
private theorem ofHom_apply_tmul {M N P : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [AddCommGroup P] [Module R P] (φ : M ⊗[R] N →ₗ[R] P) (m : M) (n : N) :
    (ModuleCat.ofHom φ : ModuleCat.of R M ⊗ ModuleCat.of R N ⟶ ModuleCat.of R P) (m ⊗ₜ[R] n) =
      φ (m ⊗ₜ[R] n) :=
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
    -- The field is stated with the enriched hom objects `X ⟶[ModuleCat R] Y`. Restate it with
    -- `ModuleCat.of R (X ⟶ Y)` carriers: after only `simp only [comp_apply, id_apply]` the scalar
    -- `1` keeps the tensor-unit carrier and `LinearMap.toSpanSingleton_apply_one` does not fire.
    change (ModuleCat.ofHom (TensorProduct.lift (Linear.comp (S := R) X X Y)))
      ((ModuleCat.ofHom (LinearMap.toSpanSingleton R (X ⟶ X) (𝟙 X)) ▷
        ModuleCat.of R (X ⟶ Y)) ((λ_ (ModuleCat.of R (X ⟶ Y))).inv f)) = f
    rw [ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
      ModuleCat.MonoidalCategory.whiskerRight_apply]
    rw [ofHom_apply_tmul]
    simp only [lift_comp_tmul, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply_one,
      Category.id_comp]
  comp_id X Y := by
    apply ModuleCat.hom_ext
    ext f
    -- As in `id_comp`, restate with `ModuleCat.of` carriers before rewriting the unitor.
    change (ModuleCat.ofHom (TensorProduct.lift (Linear.comp (S := R) X Y Y)))
      ((ModuleCat.of R (X ⟶ Y) ◁
        ModuleCat.ofHom (LinearMap.toSpanSingleton R (Y ⟶ Y) (𝟙 Y)))
          ((ρ_ (ModuleCat.of R (X ⟶ Y))).inv f)) = f
    rw [ModuleCat.MonoidalCategory.rightUnitor_inv_apply,
      ModuleCat.MonoidalCategory.whiskerLeft_apply]
    rw [ofHom_apply_tmul]
    simp only [lift_comp_tmul, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply_one,
      Category.comp_id]
  assoc W X Y Z := by
    apply ModuleCat.MonoidalCategory.tensor_ext₃
    intro f g h
    -- `tensor_ext₃` leaves the goal stated with enriched hom objects; as in `id_comp`, restate it
    -- with `ModuleCat.of` carriers so the associator and whiskering application lemmas match.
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
    rw [ofHom_apply_tmul, ofHom_apply_tmul, ofHom_apply_tmul, ofHom_apply_tmul]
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
    -- Restate the field with `ModuleCat.of` carriers (as in `id_comp`); the morphism computations
    -- below then use the public ModuleCat and tensor APIs.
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
    -- Extensionality exposes linear maps, but the composed ModuleCat maps still have dependent
    -- carriers; state their application before invoking the canonical unitor/tensor API.
    change (LinearMap.toSpanSingleton R (X ⟶ Z) (f ≫ g)) 1 =
      (ModuleCat.ofHom (TensorProduct.lift (Linear.comp (S := R) X Y Z)))
        ((ModuleCat.ofHom (LinearMap.toSpanSingleton R (X ⟶ Y) f) ⊗ₘ
          ModuleCat.ofHom (LinearMap.toSpanSingleton R (Y ⟶ Z) g))
            ((λ_ (𝟙_ (ModuleCat.{u} R))).inv (1 : R)))
    rw [ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul]
    -- The remaining equality is between underlying linear maps on a pure tensor.
    change (LinearMap.toSpanSingleton R (X ⟶ Z) (f ≫ g)) 1 =
      (TensorProduct.lift (Linear.comp (S := R) X Y Z))
        ((LinearMap.toSpanSingleton R (X ⟶ Y) f) 1 ⊗ₜ[R]
          (LinearMap.toSpanSingleton R (Y ⟶ Z) g) 1)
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
        -- Restate the field with the `ModuleCat.ofHom` maps that `eId` and `map` are defined as, so
        -- `ModuleCat.hom_comp` and `ModuleCat.hom_ofHom` apply.
        change ModuleCat.ofHom (LinearMap.toSpanSingleton R (X ⟶ X) (𝟙 X)) ≫
          ModuleCat.ofHom (F.mapLinearMap R) =
            ModuleCat.ofHom (LinearMap.toSpanSingleton R
              (F.obj X ⟶ F.obj X) (𝟙 (F.obj X)))
        apply ModuleCat.hom_ext
        apply LinearMap.ext_ring
        simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
          LinearMap.toSpanSingleton_apply_one]
        rw [F.coe_mapLinearMap R, F.map_id]
      map_comp X Y Z := by
        -- Restate the field with the `ModuleCat.ofHom` maps that `eComp` and `map` are defined as;
        -- the elementwise rewriting below uses `tensorHom_tmul`, `ofHom_apply_tmul`,
        -- `coe_mapLinearMap` and `lift_comp_tmul`.
        change ModuleCat.ofHom (TensorProduct.lift (CategoryTheory.Linear.comp
          (S := R) X Y Z)) ≫ ModuleCat.ofHom (F.mapLinearMap R) =
            (ModuleCat.ofHom (F.mapLinearMap R) ⊗ₘ
              ModuleCat.ofHom (F.mapLinearMap R)) ≫
                ModuleCat.ofHom (TensorProduct.lift (CategoryTheory.Linear.comp
                  (S := R) (F.obj X) (F.obj Y) (F.obj Z)))
        apply ModuleCat.hom_ext
        apply TensorProduct.ext'
        intro f g
        -- After tensor extensionality the goal is again stated with enriched hom objects; restate
        -- it with `ModuleCat.of` carriers so `tensorHom_tmul` matches.
        change F.map ((TensorProduct.lift (CategoryTheory.Linear.comp
          (S := R) X Y Z)) (f ⊗ₜ[R] g)) =
          (ModuleCat.ofHom (TensorProduct.lift (CategoryTheory.Linear.comp
            (S := R) (F.obj X) (F.obj Y) (F.obj Z))))
              ((ModuleCat.ofHom (F.mapLinearMap R) ⊗ₘ
                ModuleCat.ofHom (F.mapLinearMap R)) (f ⊗ₜ[R] g))
        rw [ModuleCat.MonoidalCategory.tensorHom_tmul, CategoryTheory.Linear.ofHom_apply_tmul]
        simp only [ModuleCat.hom_ofHom, F.coe_mapLinearMap R, CategoryTheory.Linear.lift_comp_tmul,
          F.map_comp] }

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
  exact F.mapLinearMap_apply R f

end CategoryTheory.Functor
