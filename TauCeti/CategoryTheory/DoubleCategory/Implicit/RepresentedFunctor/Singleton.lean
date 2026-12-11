/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Bicategory
import TauCeti.CategoryTheory.Bicategory.Functor.Pseudofunctor
import TauCeti.CategoryTheory.Iso.HEq

/-!
# Naturality of singleton inclusion

For a double functor preserving horizontal representation, singleton inclusion commutes
with its actions on the generator and path bicategories. This is an equality of complete
pseudofunctors: the chosen nullary and binary comparisons are preserved as well as the
objects, arrows, and globular cells. Only a horizontal representation is required, so the
same result applies after transposition or with an empty vertical generating quiver.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definitions 3.1–3.3 and Remark 3.5.
-/

public section

universe s₁ s₂ u₁ u₂ h₁ h₂ v₁ v₂

namespace TauCeti.ImplicitDoubleFunctor.PreservesHorizontalRepresentation

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {V₂ : Quiver.{v₂} O₂}
  {D₁ : ImplicitDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : ImplicitDoubleCategory.{s₂} O₂ H₂ V₂}
  {F : ImplicitDoubleFunctor D₁ D₂}
  {R₁ : D₁.HorizontalRepresentation} {R₂ : D₂.HorizontalRepresentation}
  (hF : F.PreservesHorizontalRepresentation R₁ R₂)

private theorem singleton_naturality_pre :
    (R₁.singletonPseudofunctor.comp
        F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor).toPrelaxFunctor =
      (hF.generatorPseudofunctor.toPseudofunctor.comp
        R₂.singletonPseudofunctor).toPrelaxFunctor := by
  rw [Pseudofunctor.comp_toPrelaxFunctor, Pseudofunctor.comp_toPrelaxFunctor]
  apply PrelaxFunctor.hext
  · intro a; rfl
  · intro a b f
    exact heq_of_eq (HorizontalGlobular.ext (F.hMap_toPath f))
  · intro a b f g α
    -- Express the composite prelax `map₂` on both sides as nested `map₂` applications.
    change F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂
        (R₁.singletonPseudofunctor.map₂ α) ≍
      R₂.singletonPseudofunctor.map₂ (hF.generatorPseudofunctor.map₂ α)
    apply (conj_eqToHom_iff_heq _ _
      (HorizontalGlobular.ext (F.hMap_toPath f))
      (HorizontalGlobular.ext (F.hMap_toPath g))).1
    apply HorizontalGlobular.hom_ext
    -- Bridge the `HorizontalBicategory` hom-category instance and `HorizontalGlobular`.
    erw [HorizontalGlobular.eqToHom_comp_eqToHom_cell]
    rw [StrictDoubleFunctor.mapHorizontalBicategory_map₂_cell]
    simp only [BicategoryInductionData.inclusion_map₂, generatorPseudofunctor_map₂_cell]
    exact eq_of_heq ((Cell.cast_heq ..).trans
      (((Cell.cast_heq ..).trans (Cell.cast_heq ..)).symm))

private theorem singleton_comparison_heq {a b : O₁}
    {p₁ q₁ : (⟨a⟩ : D₁.HorizontalBicategory) ⟶ ⟨b⟩}
    {q₁' : F.toStrictDoubleFunctor.mapHorizontalBicategory.obj ⟨a⟩ ⟶
      F.toStrictDoubleFunctor.mapHorizontalBicategory.obj ⟨b⟩}
    {u₂ v₂ : (⟨F.obj a⟩ : R₂.GeneratorBicategory) ⟶ ⟨F.obj b⟩}
    {q₂ : R₂.singletonPseudofunctor.obj ⟨F.obj a⟩ ⟶ R₂.singletonPseudofunctor.obj ⟨F.obj b⟩}
    (α₁ : p₁ ≅ q₁)
    (e₁ : F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.map q₁ ≅ q₁')
    {hq₁ : F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.map q₁ = q₁'}
    (he₁ : e₁ = eqToIso hq₁)
    (e₂ : u₂ ≅ v₂) {hu₂ : u₂ = v₂} (he₂ : e₂ = eqToIso hu₂)
    (α₂ : R₂.singletonPseudofunctor.map v₂ ≅ q₂)
    (hp : F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.map p₁ =
      R₂.singletonPseudofunctor.map u₂)
    (hq : q₁' = q₂)
    (hcell : HEq (F.map α₁.hom.cell) α₂.hom.cell) :
    HEq ((F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.map₂Iso α₁) ≪≫ e₁)
      ((R₂.singletonPseudofunctor.map₂Iso e₂) ≪≫ α₂) := by
  subst he₁ he₂ hq₁ hu₂
  apply Iso.hext _ _ hp hq
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, eqToIso_refl, Iso.refl_hom,
    PrelaxFunctor.map₂_id, Category.comp_id, Category.id_comp]
  apply (conj_eqToHom_iff_heq _ _ hp hq).1
  apply HorizontalGlobular.hom_ext
  -- Bridge the `HorizontalBicategory` hom-category instance and `HorizontalGlobular`.
  erw [HorizontalGlobular.eqToHom_comp_eqToHom_cell]
  rw [StrictDoubleFunctor.mapHorizontalBicategory_map₂_cell]
  exact eq_of_heq ((Cell.cast_heq ..).trans (hcell.trans (Cell.cast_heq ..).symm))

private theorem singleton_naturality_mapId (a : R₁.GeneratorBicategory) :
    HEq ((R₁.singletonPseudofunctor.comp
        F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor).mapId a)
      ((hF.generatorPseudofunctor.toPseudofunctor.comp
        R₂.singletonPseudofunctor).mapId a) := by
  rw [Pseudofunctor.comp_mapId, Pseudofunctor.comp_mapId]
  exact singleton_comparison_heq (F := F) (R₂ := R₂)
    (R₁.singletonPseudofunctor.mapId a)
    (F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.mapId _)
    (StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso _ _)
    (hF.generatorPseudofunctor.toPseudofunctor.mapId a)
    (StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso _ _)
    (R₂.singletonPseudofunctor.mapId (hF.generatorPseudofunctor.obj a))
    (HorizontalGlobular.ext (F.hMap_toPath (R₁.unit a.obj))) rfl
    (hF.map_unitIso_inv_heq a.obj)

private theorem singleton_naturality_mapComp {a b c : R₁.GeneratorBicategory}
    (f : a ⟶ b) (g : b ⟶ c) :
    HEq ((R₁.singletonPseudofunctor.comp
        F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor).mapComp f g)
      ((hF.generatorPseudofunctor.toPseudofunctor.comp
        R₂.singletonPseudofunctor).mapComp f g) := by
  rw [Pseudofunctor.comp_mapComp, Pseudofunctor.comp_mapComp]
  exact singleton_comparison_heq (F := F) (R₂ := R₂)
    (R₁.singletonPseudofunctor.mapComp f g)
    (F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.mapComp _ _)
    (StrictPseudofunctor.mapComp_eq_eqToIso _ _ _)
    (hF.generatorPseudofunctor.toPseudofunctor.mapComp f g)
    (StrictPseudofunctor.mapComp_eq_eqToIso _ _ _)
    (R₂.singletonPseudofunctor.mapComp _ _)
    (HorizontalGlobular.ext (F.hMap_toPath (R₁.mul f g)))
    (congrArg₂ (· ≫ ·) (HorizontalGlobular.ext (F.hMap_toPath f))
      (HorizontalGlobular.ext (F.hMap_toPath g)))
    (hF.map_mulIso_inv_heq f g)

/-- Singleton inclusion commutes with a representation-preserving double functor,
including the nullary and binary comparison isomorphisms. -/
theorem singletonPseudofunctor_naturality :
    R₁.singletonPseudofunctor.comp F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor =
      hF.generatorPseudofunctor.toPseudofunctor.comp R₂.singletonPseudofunctor :=
  Pseudofunctor.hext hF.singleton_naturality_pre hF.singleton_naturality_mapId
    hF.singleton_naturality_mapComp

end TauCeti.ImplicitDoubleFunctor.PreservesHorizontalRepresentation
