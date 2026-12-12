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
      rfl
    · erw [← cancel_mono Y.core.ι, Functor.OplaxMonoidal.δ_snd, coreFunctor_map, core.map_ι]
      rfl
  exact Functor.Monoidal.ofOplaxMonoidal _

open Functor.LaxMonoidal

/-- On the unit object the core comparison is inverse to the inclusion. -/
@[simp, reassoc]
lemma coreFunctor.ε_ι : ε coreFunctor.{u} ≫ (𝟙_ SSet.{u}).core.ι = 𝟙 _ :=
  toUnit_unique _ _

/-- The tensor comparison identifies a pair of simplices in the cores with the
corresponding simplex of the product. -/
@[simp, reassoc]
lemma coreFunctor.μ_ι (X Y : SSet.{u}) :
    μ coreFunctor X Y ≫ (X ⊗ Y).core.ι = X.core.ι ⊗ₘ Y.core.ι := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · erw [Category.assoc, ← core.map_ι, ← coreFunctor_map, Functor.Monoidal.μ_fst_assoc,
      tensorHom_fst]
    rfl
  · erw [Category.assoc, ← core.map_ι, ← coreFunctor_map, Functor.Monoidal.μ_snd_assoc,
      tensorHom_snd]
    rfl

namespace coreFunctor

variable (C : Type v) [EnrichedCategory SSet.{u} C]

/-- If the original mapping objects are quasicategories, restricting to their cores
produces a locally Kan simplicial enrichment. -/
instance kanComplex_eHom (X Y : TransportEnrichment coreFunctor.{u} C)
    [h : Quasicategory (EnrichedCategory.Hom (C := C) (V := SSet) X Y)] :
    KanComplex (X ⟶[SSet] Y) :=
  @core.kanComplex _ h

/-- The identity on objects and the core inclusion on mapping simplicial sets. -/
@[expose, simps]
noncomputable def inclusion :
    EnrichedFunctor SSet (TransportEnrichment coreFunctor.{u} C) C where
  obj X := X
  map X Y := (EnrichedCategory.Hom (C := C) (V := SSet) X Y).core.ι
  map_id X := by
    erw [TransportEnrichment.eId_eq, Category.assoc, coreFunctor_map, core.map_ι, ε_ι_assoc]
  map_comp X Y Z := by
    erw [TransportEnrichment.eComp_eq, Category.assoc, coreFunctor_map, core.map_ι, μ_ι_assoc]
    rfl

variable {D : Type*} [EnrichedCategory SSet.{u} D]

/-- Lift a simplicial functor whose maps on mapping objects take every edge to an
equivalence. For locally Kan sources, `range_le_core_of_kanComplex` supplies this condition. -/
@[expose, simps]
noncomputable def lift (F : EnrichedFunctor SSet D C)
    (h : ∀ X Y, Subcomplex.range (F.map X Y) ≤ (F.obj X ⟶[SSet] F.obj Y).core) :
    EnrichedFunctor SSet D (TransportEnrichment coreFunctor.{u} C) where
  obj := F.obj
  map X Y := Subcomplex.lift _ (h X Y)
  map_id X := by
    apply (cancel_mono (F.obj X ⟶[SSet] F.obj X).core.ι).1
    erw [Category.assoc, Subcomplex.lift_ι, F.map_id, TransportEnrichment.eId_eq,
      Category.assoc, coreFunctor_map, core.map_ι, ε_ι_assoc]
  map_comp X Y Z := by
    apply (cancel_mono (F.obj X ⟶[SSet] F.obj Z).core.ι).1
    erw [Category.assoc, Subcomplex.lift_ι, F.map_comp, Category.assoc,
      TransportEnrichment.eComp_eq, Category.assoc, coreFunctor_map, core.map_ι, μ_ι_assoc,
      tensorHom_comp_tensorHom_assoc, Subcomplex.lift_ι, Subcomplex.lift_ι]

/-- Universal property of the enrichment in cores. Composition with the inclusion
identifies simplicial functors into it with exactly the functors landing in the
core of each mapping object. -/
@[expose, simps apply_coe symm_apply]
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

variable {E : Type*} [EnrichedCategory SSet.{u} E] {C}

/-- A simplicial functor restricts to cores on the mapping objects. -/
@[expose, simps]
noncomputable def mapEnriched (F : EnrichedFunctor SSet D C) :
    EnrichedFunctor SSet (TransportEnrichment coreFunctor.{u} D)
      (TransportEnrichment coreFunctor.{u} C) where
  obj := F.obj
  map X Y := coreFunctor.map (F.map X Y)
  map_id X := by
    erw [TransportEnrichment.eId_eq, Category.assoc, ← coreFunctor.map_comp, F.map_id,
      TransportEnrichment.eId_eq]
  map_comp X Y Z := by
    erw [TransportEnrichment.eComp_eq, Category.assoc, ← coreFunctor.map_comp, F.map_comp,
      Functor.map_comp, TransportEnrichment.eComp_eq, μ_natural_assoc]

@[simp]
lemma mapEnriched_id : mapEnriched (EnrichedFunctor.id SSet C) = EnrichedFunctor.id SSet _ := by
  refine EnrichedFunctor.ext SSet (fun _ ↦ rfl) fun X Y ↦ ?_
  erw [eqToHom_refl, Category.comp_id, mapEnriched_map, EnrichedFunctor.id_map, coreFunctor.map_id]
  rfl

@[simp]
lemma mapEnriched_comp (F : EnrichedFunctor SSet D C) (G : EnrichedFunctor SSet C E) :
    mapEnriched (F.comp SSet G) = (mapEnriched F).comp SSet (mapEnriched G) := by
  refine EnrichedFunctor.ext SSet (fun _ ↦ rfl) fun X Y ↦ ?_
  erw [eqToHom_refl, Category.comp_id, mapEnriched_map, EnrichedFunctor.comp_map,
    Functor.map_comp, EnrichedFunctor.comp_map, mapEnriched_map, mapEnriched_map]
  rfl

end coreFunctor

end SSet
