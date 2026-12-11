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
  apply PrelaxFunctor.hext
  · intro a; rfl
  · intro a b f
    exact heq_of_eq (HorizontalGlobular.ext (F.hMap_toPath f))
  · intro a b f g α
    apply (conj_eqToHom_iff_heq _ _
      (HorizontalGlobular.ext (F.hMap_toPath f))
      (HorizontalGlobular.ext (F.hMap_toPath g))).1
    apply HorizontalGlobular.hom_ext
    erw [HorizontalGlobular.eqToHom_comp_eqToHom_cell]
    dsimp only [Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp]
    simp only [BicategoryInductionData.inclusion_map₂, generatorPseudofunctor_map₂_cell]
    erw [StrictDoubleFunctor.mapHorizontalBicategory_map₂_cell]
    exact eq_of_heq ((Cell.cast_heq ..).trans
      (((Cell.cast_heq ..).trans (Cell.cast_heq ..)).symm))

private theorem singleton_naturality_mapId (a : R₁.GeneratorBicategory) :
    HEq ((R₁.singletonPseudofunctor.comp
        F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor).mapId a)
      ((hF.generatorPseudofunctor.toPseudofunctor.comp
        R₂.singletonPseudofunctor).mapId a) := by
  apply Iso.hext _ _
    (HorizontalGlobular.ext (F.hMap_toPath (R₁.unit a.obj))) rfl
  -- Re-elaborate the hom-category instances of the composite comparison isomorphisms.
  rw [Pseudofunctor.comp_mapId, Pseudofunctor.comp_mapId]
  erw [Iso.trans_hom, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_hom, StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso,
    StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso, eqToIso.hom, eqToIso.hom,
    PrelaxFunctor.map₂_eqToHom]
  apply (conj_eqToHom_iff_heq _ _
    (HorizontalGlobular.ext (F.hMap_toPath (R₁.unit a.obj))) rfl).1
  apply HorizontalGlobular.hom_ext
  erw [HorizontalGlobular.eqToHom_comp_eqToHom_cell]
  simp only [BicategoryInductionData.inclusion_mapId,
    HorizontalRepresentation.inductionData_mapUnit, Iso.symm_hom]
  erw [HorizontalGlobular.comp_eqToHom_cell, HorizontalGlobular.eqToHom_comp_cell,
    StrictDoubleFunctor.mapHorizontalBicategory_map₂_cell]
  exact eq_of_heq ((Cell.cast_heq ..).trans ((Cell.cast_heq ..).trans
    ((hF.map_unitIso_inv_heq a.obj).trans
      (((Cell.cast_heq ..).trans (Cell.cast_heq ..)).symm))))

private theorem singleton_naturality_mapComp {a b c : R₁.GeneratorBicategory}
    (f : a ⟶ b) (g : b ⟶ c) :
    HEq ((R₁.singletonPseudofunctor.comp
        F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor).mapComp f g)
      ((hF.generatorPseudofunctor.toPseudofunctor.comp
        R₂.singletonPseudofunctor).mapComp f g) := by
  apply Iso.hext _ _
    (HorizontalGlobular.ext (F.hMap_toPath (R₁.mul f g)))
    (congrArg₂ (· ≫ ·) (HorizontalGlobular.ext (F.hMap_toPath f))
      (HorizontalGlobular.ext (F.hMap_toPath g)))
  -- The two composites have equal, but differently packaged, singleton endpoints.
  rw [Pseudofunctor.comp_mapComp, Pseudofunctor.comp_mapComp]
  erw [Iso.trans_hom, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_hom, StrictPseudofunctor.mapComp_eq_eqToIso,
    StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.hom,
    PrelaxFunctor.map₂_eqToHom]
  apply (conj_eqToHom_iff_heq _ _
    (HorizontalGlobular.ext (F.hMap_toPath (R₁.mul f g)))
    (congrArg₂ (· ≫ ·) (HorizontalGlobular.ext (F.hMap_toPath f))
      (HorizontalGlobular.ext (F.hMap_toPath g)))).1
  apply HorizontalGlobular.hom_ext
  erw [HorizontalGlobular.eqToHom_comp_eqToHom_cell]
  simp only [BicategoryInductionData.inclusion_mapComp,
    HorizontalRepresentation.inductionData_mapMul, Iso.symm_hom]
  erw [HorizontalGlobular.comp_eqToHom_cell, HorizontalGlobular.eqToHom_comp_cell,
    StrictDoubleFunctor.mapHorizontalBicategory_map₂_cell]
  exact eq_of_heq ((Cell.cast_heq ..).trans ((Cell.cast_heq ..).trans
    ((hF.map_mulIso_inv_heq f g).trans
      (((Cell.cast_heq ..).trans (Cell.cast_heq ..)).symm))))

/-- Singleton inclusion commutes with a representation-preserving double functor,
including the nullary and binary comparison isomorphisms. -/
theorem singletonPseudofunctor_naturality :
    R₁.singletonPseudofunctor.comp F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor =
      hF.generatorPseudofunctor.toPseudofunctor.comp R₂.singletonPseudofunctor :=
  Pseudofunctor.hext hF.singleton_naturality_pre hF.singleton_naturality_mapId
    hF.singleton_naturality_mapComp

end TauCeti.ImplicitDoubleFunctor.PreservesHorizontalRepresentation
