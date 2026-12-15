/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Enriched.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.OuterHorn.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber

/-!
# Changing a simplicial enrichment to the cores of its mapping objects

The core of a simplicial set is compatible with the cartesian monoidal structure.
It therefore gives a change of enrichment by Mathlib's `TransportEnrichment`.
For instance, on a category enriched in quasicategories this gives the Kan mapping
spaces of functors and invertible transformations, retaining all higher simplices.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory EnrichedCategory

universe u v

namespace SSet

/-- The core functor preserves the cartesian monoidal structure on simplicial sets. -/
noncomputable instance coreFunctor.monoidal : coreFunctor.{u}.Monoidal := by
  letI := Functor.OplaxMonoidal.ofChosenFiniteProducts coreFunctor.{u}
  have : IsIso (Functor.OplaxMonoidal.η coreFunctor.{u}) := by
    -- The unit comparison and core inclusion are both maps to the terminal unit.
    rw [show Functor.OplaxMonoidal.η coreFunctor.{u} = (𝟙_ SSet.{u}).core.ι from
      toUnit_unique _ _]
    have : KanComplex (𝟙_ SSet.{u}) :=
      kanComplex_of_isTerminal (isTerminalTensorUnit (C := SSet.{u}))
    exact isIso_core_ι
  have (X Y : SSet.{u}) : IsIso (Functor.OplaxMonoidal.δ coreFunctor X Y) := by
    let i : coreFunctor.obj (X ⊗ Y) ≅ coreFunctor.obj X ⊗ coreFunctor.obj Y :=
      Subcomplex.eqToIso (core_tensor X Y) ≪≫ X.core.prodIso Y.core
    suffices Functor.OplaxMonoidal.δ coreFunctor X Y = i.hom by rw [this]; infer_instance
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · erw [← cancel_mono X.core.ι, Functor.OplaxMonoidal.δ_fst, coreFunctor_map, core.map_ι]
      -- The product isomorphism projects to the first coordinate of the subtype.
      rfl
    · erw [← cancel_mono Y.core.ι, Functor.OplaxMonoidal.δ_snd, coreFunctor_map, core.map_ι]
      -- The second projection likewise forgets membership in the core.
      rfl
  exact Functor.Monoidal.ofOplaxMonoidal _

open Functor.LaxMonoidal

/-- On the unit object the core comparison is inverse to the inclusion. -/
@[reassoc (attr := simp)]
lemma coreFunctor.ε_ι : ε coreFunctor.{u} ≫ (𝟙_ SSet.{u}).core.ι = 𝟙 _ :=
  toUnit_unique _ _

/-- The tensor comparison identifies a pair of simplices in the cores with the
corresponding simplex of the product. -/
@[reassoc (attr := simp)]
lemma coreFunctor.μ_ι (X Y : SSet.{u}) :
    μ coreFunctor X Y ≫ (X ⊗ Y).core.ι = X.core.ι ⊗ₘ Y.core.ι := by
  -- After projection the comparison uses the definitional equality between
  -- coreFunctor.obj X and the simplicial set underlying X.core.
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · erw [Category.assoc, ← core.map_ι, ← coreFunctor_map, Functor.Monoidal.μ_fst_assoc,
      tensorHom_fst]
    rfl
  · erw [Category.assoc, ← core.map_ι, ← coreFunctor_map, Functor.Monoidal.μ_snd_assoc,
      tensorHom_snd]
    rfl

namespace coreFunctor

variable (C : Type v) [EnrichedCategory SSet.{u} C]

/-- The transported mapping object is the core of the original mapping object. -/
lemma eHom_eq (X Y : TransportEnrichment coreFunctor.{u} C) :
    (X ⟶[SSet] Y) = (EnrichedCategory.Hom (C := C) (V := SSet) X Y).core :=
  rfl

/-- The inclusion into the original mapping object preserves the enriched identity. -/
@[reassoc, simp]
lemma eId_ι (X : TransportEnrichment coreFunctor.{u} C) :
    eId SSet X ≫ (EnrichedCategory.Hom (C := C) (V := SSet) X X).core.ι =
      eId (C := C) SSet X := by
  -- The transported hom and the core agree at default transparency.
  erw [TransportEnrichment.eId_eq, Category.assoc, coreFunctor_map, core.map_ι, ε_ι_assoc]

/-- The inclusion into the original mapping object preserves enriched composition. -/
@[reassoc, simp]
lemma eComp_ι (X Y Z : TransportEnrichment coreFunctor.{u} C) :
    eComp SSet X Y Z ≫ (EnrichedCategory.Hom (C := C) (V := SSet) X Z).core.ι =
      ((EnrichedCategory.Hom (C := C) (V := SSet) X Y).core.ι ⊗ₘ
        (EnrichedCategory.Hom (C := C) (V := SSet) Y Z).core.ι) ≫
          eComp (C := C) SSet X Y Z := by
  -- The transported composition uses the tensor comparison on the original homs.
  erw [TransportEnrichment.eComp_eq, Category.assoc, coreFunctor_map, core.map_ι, μ_ι_assoc]
  rfl

/-- If the original mapping objects are quasicategories, restricting to their cores
produces a locally Kan simplicial enrichment. -/
instance kanComplex_eHom (X Y : TransportEnrichment coreFunctor.{u} C)
    [h : Quasicategory (EnrichedCategory.Hom (C := C) (V := SSet) X Y)] :
    KanComplex (X ⟶[SSet] Y) := by
  rw [eHom_eq]
  infer_instance

/-- The identity on objects and the core inclusion on mapping simplicial sets. -/
noncomputable def inclusion :
    EnrichedFunctor SSet (TransportEnrichment coreFunctor.{u} C) C where
  obj X := X
  map X Y := (EnrichedCategory.Hom (C := C) (V := SSet) X Y).core.ι
  map_id X := eId_ι C X
  map_comp X Y Z := eComp_ι C X Y Z

/-- The inclusion fixes objects. -/
@[simp]
lemma inclusion_obj (X : TransportEnrichment coreFunctor.{u} C) :
    (inclusion C).obj X = (X : C) := (rfl)

/-- The map on hom objects is the core inclusion, after identifying the endpoints. -/
@[simp]
lemma inclusion_map (X Y : TransportEnrichment coreFunctor.{u} C) :
    (inclusion C).map X Y ≫ eqToHom (by rw [inclusion_obj, inclusion_obj]) =
      (EnrichedCategory.Hom (C := C) (V := SSet) X Y).core.ι := by
  erw [eqToHom_refl, Category.comp_id]
  rfl

variable {D : Type*} [EnrichedCategory SSet.{u} D]

/-- Lift a simplicial functor whose maps on mapping objects take every edge to an
equivalence. For locally Kan sources, `range_le_core_of_kanComplex` supplies this condition. -/
noncomputable def lift (F : EnrichedFunctor SSet D C)
    (h : ∀ X Y, Subcomplex.range (F.map X Y) ≤ (F.obj X ⟶[SSet] F.obj Y).core) :
    EnrichedFunctor SSet D (TransportEnrichment coreFunctor.{u} C) where
  obj := F.obj
  map X Y := Subcomplex.lift _ (h X Y)
  map_id X := by
    apply (cancel_mono (F.obj X ⟶[SSet] F.obj X).core.ι).1
    erw [Category.assoc, Subcomplex.lift_ι, F.map_id, eId_ι]
  map_comp X Y Z := by
    apply (cancel_mono (F.obj X ⟶[SSet] F.obj Z).core.ι).1
    -- Cancel the core inclusion, reducing to the original functor's composition law.
    erw [Category.assoc, Subcomplex.lift_ι, F.map_comp, Category.assoc, eComp_ι]
    erw [tensorHom_comp_tensorHom_assoc, Subcomplex.lift_ι, Subcomplex.lift_ι]

/-- The lift has the same object function as the given functor. -/
@[simp]
lemma lift_obj (F : EnrichedFunctor SSet D C)
    (h : ∀ X Y, Subcomplex.range (F.map X Y) ≤ (F.obj X ⟶[SSet] F.obj Y).core) (X : D) :
    (lift C F h).obj X = F.obj X := (rfl)

/-- Composing the lifted map on hom objects with the core inclusion recovers the given map. -/
@[simp]
lemma lift_map (F : EnrichedFunctor SSet D C)
    (h : ∀ X Y, Subcomplex.range (F.map X Y) ≤ (F.obj X ⟶[SSet] F.obj Y).core) (X Y : D) :
    (lift C F h).map X Y ≫ eqToHom (by rw [lift_obj, lift_obj]; rfl) ≫
      (F.obj X ⟶[SSet] F.obj Y).core.ι = F.map X Y := by
  erw [eqToHom_refl, Category.id_comp]
  exact Subcomplex.lift_ι _ (h X Y)

/-- Universal property of the enrichment in cores. Composition with the inclusion
identifies simplicial functors into it with exactly the functors landing in the
core of each mapping object. -/
noncomputable def functorEquiv :
    EnrichedFunctor SSet D (TransportEnrichment coreFunctor.{u} C) ≃
      {F : EnrichedFunctor SSet D C //
        ∀ X Y, Subcomplex.range (F.map X Y) ≤ (F.obj X ⟶[SSet] F.obj Y).core} where
  toFun F := ⟨F.comp SSet (inclusion C), fun X Y ↦ by
    rintro n _ ⟨x, rfl⟩
    exact ((F.map X Y).app n x).property⟩
  invFun F := lift C F.val F.property
  left_inv F := by
    refine EnrichedFunctor.ext SSet (fun _ ↦ rfl) fun X Y ↦ ?_
    erw [eqToHom_refl, Category.comp_id]
    apply (cancel_mono (EnrichedCategory.Hom (C := C) (V := SSet) (F.obj X) (F.obj Y)).core.ι).1
    dsimp only [lift, EnrichedFunctor.comp, inclusion]
    erw [Subcomplex.lift_ι]
  right_inv F := by
    apply Subtype.ext
    refine EnrichedFunctor.ext SSet (fun _ ↦ rfl) fun X Y ↦ ?_
    erw [eqToHom_refl, Category.comp_id]
    dsimp only [lift, EnrichedFunctor.comp, inclusion]
    erw [Subcomplex.lift_ι]

/-- The forward map composes with the inclusion. -/
@[simp]
lemma functorEquiv_apply_coe (F : EnrichedFunctor SSet D (TransportEnrichment coreFunctor.{u} C)) :
    ((functorEquiv C) F).val = F.comp SSet (inclusion C) := (rfl)

/-- The inverse map lifts the given functor to the cores of the hom objects. -/
@[simp]
lemma functorEquiv_symm_apply (F : {F : EnrichedFunctor SSet D C //
    ∀ X Y, Subcomplex.range (F.map X Y) ≤ (F.obj X ⟶[SSet] F.obj Y).core}) :
    (functorEquiv C).symm F = lift C F.val F.property := (rfl)

end coreFunctor

end SSet

namespace CategoryTheory.EnrichedFunctor

open SSet Functor.LaxMonoidal

variable {C D E : Type*} [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]
  [EnrichedCategory SSet.{u} E]

/-- A simplicial functor restricts to cores on the mapping objects. -/
noncomputable def mapCore (F : EnrichedFunctor SSet D C) :
    EnrichedFunctor SSet (TransportEnrichment SSet.coreFunctor.{u} D)
      (TransportEnrichment SSet.coreFunctor.{u} C) where
  obj := F.obj
  map X Y := SSet.coreFunctor.map (F.map X Y)
  map_id X := by
    erw [TransportEnrichment.eId_eq, Category.assoc, ← SSet.coreFunctor.map_comp, F.map_id,
      TransportEnrichment.eId_eq]
  map_comp X Y Z := by
    erw [TransportEnrichment.eComp_eq, Category.assoc, ← SSet.coreFunctor.map_comp, F.map_comp,
      Functor.map_comp, TransportEnrichment.eComp_eq, μ_natural_assoc]

/-- Restricting to cores leaves the object function unchanged. -/
@[simp]
lemma mapCore_obj (F : EnrichedFunctor SSet D C)
    (X : TransportEnrichment SSet.coreFunctor.{u} D) :
    F.mapCore.obj X = F.obj X := (rfl)

/-- On mapping objects a functor between core enrichments acts by its map of cores. -/
@[simp]
lemma mapCore_map (F : EnrichedFunctor SSet D C)
    (X Y : TransportEnrichment SSet.coreFunctor.{u} D) :
    F.mapCore.map X Y ≫ eqToHom (by rw [mapCore_obj, mapCore_obj]; rfl) =
      SSet.coreFunctor.map (F.map X Y) := by
  erw [eqToHom_refl, Category.comp_id]
  rfl

@[simp]
lemma mapCore_id : mapCore (EnrichedFunctor.id SSet C) = EnrichedFunctor.id SSet _ := by
  refine EnrichedFunctor.ext SSet (fun _ ↦ rfl) fun X Y ↦ ?_
  dsimp only [mapCore, EnrichedFunctor.id]
  erw [eqToHom_refl, Category.comp_id, SSet.coreFunctor.map_id]
  -- Enriched identity maps are identities on the original hom objects.
  rfl

@[simp]
lemma mapCore_comp (F : EnrichedFunctor SSet D C) (G : EnrichedFunctor SSet C E) :
    mapCore (F.comp SSet G) = (mapCore F).comp SSet (mapCore G) := by
  refine EnrichedFunctor.ext SSet (fun _ ↦ rfl) fun X Y ↦ ?_
  dsimp only [mapCore, EnrichedFunctor.comp]
  erw [eqToHom_refl, Category.comp_id, Functor.map_comp]

end CategoryTheory.EnrichedFunctor
