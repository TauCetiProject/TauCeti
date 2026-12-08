/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EffectiveEpi.Extensive
public import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
public import TauCeti.CategoryTheory.Limits.Shapes.Products

/-!
# Finite effective epimorphic families in regular extensive categories

In a finitary pre-extensive category in which every epimorphism is regular, such as a
Grothendieck topos, a finite family of morphisms `π a : X a ⟶ B` is an effective epimorphic family
if and only if the induced map `∐ X ⟶ B` out of the coproduct is an epimorphism
(`CategoryTheory.effectiveEpiFamily_iff_epi_sigmaDesc`).

Mathlib proves that effective epimorphic families with finite index types in `Type` are the
families whose induced map out of the coproduct is an effective epimorphism
(`CategoryTheory.effectiveEpi_desc_iff_effectiveEpiFamily`). In any finitary pre-extensive
category this holds for finite index types in any universe
(`CategoryTheory.effectiveEpi_sigmaDesc_iff_effectiveEpiFamily`), by reindexing along `Fin n`. For
instance, the covers of a condensed set are indexed by types in the universe of its sections, so
finite subcovers are indexed by subtypes of such types.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory

variable {C : Type*} [Category* C] [FinitaryPreExtensive C]

/-- In a finitary pre-extensive category, a finite family of morphisms with common target, indexed
by a type in any universe, is effective epimorphic if and only if the induced map out of the
coproduct of their sources is an effective epimorphism. -/
theorem effectiveEpi_sigmaDesc_iff_effectiveEpiFamily {α : Type*} [Finite α] {B : C}
    (X : α → C) (π : (a : α) → X a ⟶ B) [HasCoproduct X] :
    EffectiveEpi (Sigma.desc π) ↔ EffectiveEpiFamily X π := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  refine EffectiveEpiFamily.reindex X π e.symm ?_
  rw [← effectiveEpi_desc_iff_effectiveEpiFamily, ← Sigma.reindex_hom_comp_desc]
  infer_instance

/-- In a finitary pre-extensive category in which every epimorphism is regular, a finite family of
morphisms with common target is effective epimorphic if and only if the induced map out of the
coproduct of their sources is an epimorphism. -/
theorem effectiveEpiFamily_iff_epi_sigmaDesc [IsRegularEpiCategory C] {α : Type*} [Finite α]
    {B : C} (X : α → C) (π : (a : α) → X a ⟶ B) [HasCoproduct X] :
    EffectiveEpiFamily X π ↔ Epi (Sigma.desc π) := by
  rw [← effectiveEpi_sigmaDesc_iff_effectiveEpiFamily]
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ ?_⟩
  have := IsRegularEpiCategory.regularEpiOfEpi (Sigma.desc π)
  infer_instance

end CategoryTheory
