/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Examples.Span.Functor

/-!
# Identity and composition of induced span double functors

The normal oplax double functor induced by a functor preserves identity and composition
strictly. The composition law follows from the uniqueness of the map into the chosen
pullback: the comparison for a composite functor is the composite of the two comparisons.
The same laws hold for the pseudo double functors induced by pullback-preserving functors.
These equalities identify the boundaries needed when transporting units and counits of
ordinary adjunctions to span double categories.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738,
  [arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2), Examples 6.4 and 6.20.
-/

public section

universe u₁ v₁ u₂ v₂ u₃ v₃

namespace TauCeti.SpanDbl

open CategoryTheory CategoryTheory.Limits CategoryTheory.Span
open PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct Bicategory

variable {C : Type u₁} [Category.{v₁} C] [HasPullbacks C]
  {D : Type u₂} [Category.{v₂} D] [HasPullbacks D]
  {E : Type u₃} [Category.{v₃} E] [HasPullbacks E]

/-- The identity functor acts identically on the underlying span double category. -/
@[simp]
theorem mapPrelax_id : mapPrelax (𝟭 C) = PrelaxDoubleFunctor.id (SpanDbl C) := by
  rfl

/-- Applying a composite functor to spans agrees with applying its factors successively. -/
@[simp]
theorem mapPrelax_comp (F : C ⥤ D) (G : D ⥤ E) :
    mapPrelax (F ⋙ G) = (mapPrelax F).comp (mapPrelax G) := by
  rfl

/-- The induced oplax span double functor preserves identity functors strictly. -/
@[simp]
theorem mapOplax_id : mapOplax (𝟭 C) = OplaxDoubleFunctor.id (SpanDbl C) := by
  refine OplaxDoubleFunctor.hext mapPrelax_id (fun a ↦ heq_of_eq ?_)
    (fun {a b c} m n ↦ heq_of_eq ?_)
  · apply cell_ext
    simp +instances only [mapOplax_mapUnit_hom, OplaxDoubleFunctor.id, cellId_hom]
    -- The loose identity span has apex a.of by definition.
    rfl
  · apply cell_ext
    apply SpanBicat.comp_hom_ext_apex (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩)
    all_goals
      simp +instances only [mapOplax_mapComp_hom, OplaxDoubleFunctor.id, cellId_hom]
      dsimp only [mapOplax, mapPrelax, Functor.id_obj, Functor.id_map]
      simp +instances only [SpanBicat.mapComp_hom_πₗ, SpanBicat.mapComp_hom_πᵣ,
        Functor.id_map]
      exact (Category.id_comp _).symm

private theorem mapOplax_comp_mapComp (F : C ⥤ D) (G : D ⥤ E)
    {a b c : SpanDbl C} (m : Loose a b) (n : Loose b c) :
    (mapOplax (F ⋙ G)).mapComp m n = ((mapOplax F).comp (mapOplax G)).mapComp m n := by
  apply cell_ext
  simp +instances only [OplaxDoubleFunctor.comp_mapComp, globular_comp_hom,
    PrelaxDoubleFunctor.mapGlobular_def, cell_cast_hom, mapOplax_mapComp_hom]
  -- Reduce the mapped endpoints to compare the same apex maps in the underlying category.
  dsimp only [mapOplax, mapPrelax]
  simp only [FramedHom.map_hom, FramedHom.globularEquiv_symm_apply_hom]
  exact SpanBicat.mapComp_comp_hom
    (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩)
    (Wₗ' := ⊤) (Wᵣ' := ⊤) (Wₗ'' := ⊤) (Wᵣ'' := ⊤) F G le_top le_top le_top le_top m n

/-- The induced oplax span double functor preserves composition strictly. -/
@[simp]
theorem mapOplax_comp (F : C ⥤ D) (G : D ⥤ E) :
    mapOplax (F ⋙ G) = (mapOplax F).comp (mapOplax G) := by
  refine OplaxDoubleFunctor.hext (mapPrelax_comp F G) (fun a ↦ heq_of_eq ?_)
    (fun {a b c} m n ↦ heq_of_eq ?_)
  · apply cell_ext
    simp +instances only [OplaxDoubleFunctor.comp_mapUnit, globular_comp_hom,
      PrelaxDoubleFunctor.mapGlobular_def, cell_cast_hom,
      mapOplax_mapUnit_hom]
    -- Reduce the mapped endpoints before using the apex computation rules.
    dsimp only [mapOplax, mapPrelax]
    simp +instances only [FramedHom.map_hom, FramedHom.globularEquiv_symm_apply_hom,
      SpanBicat.mapIdIso_hom_hom]
    erw [G.map_id, Category.id_comp]
    simp only [Functor.comp_obj]
  · exact mapOplax_comp_mapComp F G m n

/-- The induced pseudo span double functor preserves identity functors strictly. -/
@[simp]
theorem mapPseudo_id : mapPseudo (𝟭 C) = PseudoDoubleFunctor.id (SpanDbl C) := by
  apply PseudoDoubleFunctor.ext_toOplax
  simp

/-- The induced pseudo span double functor preserves composition strictly. -/
@[simp]
theorem mapPseudo_comp (F : C ⥤ D) (G : D ⥤ E)
    [PreservesLimitsOfShape WalkingCospan F] [PreservesLimitsOfShape WalkingCospan G] :
    mapPseudo (F ⋙ G) = (mapPseudo F).comp (mapPseudo G) := by
  apply PseudoDoubleFunctor.ext_toOplax
  simp

end TauCeti.SpanDbl
