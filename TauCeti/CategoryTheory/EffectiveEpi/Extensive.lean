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
(`CategoryTheory.effectiveEpi_desc_iff_effectiveEpiFamily`). Here the index type may live in any
universe; it is reindexed by `Fin n`. For instance, the covers of a condensed set are indexed by
types in the universe of its sections, so finite subcovers are indexed by subtypes of such types.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory

variable {C : Type*} [Category* C] [FinitaryPreExtensive C] [IsRegularEpiCategory C]

/-- In a finitary pre-extensive category in which every epimorphism is regular, a finite family of
morphisms with common target is effective epimorphic if and only if the induced map out of the
coproduct of their sources is an epimorphism. -/
theorem effectiveEpiFamily_iff_epi_sigmaDesc {α : Type*} [Finite α] {B : C} (X : α → C)
    (π : (a : α) → X a ⟶ B) [HasCoproduct X] :
    EffectiveEpiFamily X π ↔ Epi (Sigma.desc π) := by
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ ?_⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  refine EffectiveEpiFamily.reindex X π e.symm ?_
  rw [← effectiveEpi_desc_iff_effectiveEpiFamily]
  have : Epi (Sigma.desc fun k ↦ π (e.symm k)) := Sigma.epi_desc_comp_equiv e.symm π
  have := IsRegularEpiCategory.regularEpiOfEpi (Sigma.desc fun k ↦ π (e.symm k))
  infer_instance

end CategoryTheory
