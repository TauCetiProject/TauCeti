/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Bicategory
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Path.Comparison
public import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Postcomposition
import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Singleton
import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Reduction

/-!
# Naturality of the represented generator-path biequivalence

For a representation-preserving implicit double functor `F` between double categories equipped
with horizontal representations `R₁` and `R₂`, the generator-path biequivalence `pathBiequivalence`
commutes with `F`:
* the two composite endopseudofunctors on generator and path bicategories commute with the induced
  strict `2`-functors (`singletonPseudofunctor_comp_repPseudofunctor_naturality` and
  `repPseudofunctor_comp_singletonPseudofunctor_naturality`),
* the recursive comparison strong transformation `repComparisonStrongTrans` commutes with
  whiskering along the induced strict `2`-functor on path bicategories
  (`whiskerRight_repComparisonStrongTrans_heq_whiskerLeft`),
* both the counit equivalence `pathBiequivalence.counitEquiv` and the unit equivalence
  `pathBiequivalence.unitEquiv` commute heterogeneously with postcomposition and precomposition
  along the induced strict `2`-functors (`pathBiequivalence_counitEquiv_naturality` and
  `pathBiequivalence_unitEquiv_naturality`).

Neither generator bicategory is assumed strict, and only a horizontal representation is required;
`RepresentedImplicitDoubleFunctor` stores horizontal and vertical representation-preservation
proofs. Its derived corollaries are
`horizontal_whiskerRight_repComparisonStrongTrans_heq_whiskerLeft`,
`horizontal_pathBiequivalence_unitEquiv_naturality`, and
`horizontal_pathBiequivalence_counitEquiv_naturality`, together with their `vertical_` counterparts
in the same namespace.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Proposition 2.7, Definitions 3.1–3.3, and Remark 3.5.
-/

public section

universe s₁ s₂ u₁ u₂ h₁ h₂ v₁ v₂ w₁'

namespace TauCeti

open CategoryTheory CategoryTheory.Bicategory StrictDoubleCategory DoubleCategoryStruct
open scoped Bicategory Pseudofunctor.StrongTrans

namespace ImplicitDoubleFunctor.PreservesHorizontalRepresentation

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {V₂ : Quiver.{v₂} O₂}
  {D₁ : ImplicitDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : ImplicitDoubleCategory.{s₂} O₂ H₂ V₂}
  {F : ImplicitDoubleFunctor D₁ D₂}
  {R₁ : D₁.HorizontalRepresentation} {R₂ : D₂.HorizontalRepresentation}
  (hF : F.PreservesHorizontalRepresentation R₁ R₂)

include hF in
/-- Singleton inclusion followed by recursive reduction commutes with the induced strict
`2`-functor on generator bicategories, as an equality of pseudofunctors. -/
theorem singletonPseudofunctor_comp_repPseudofunctor_naturality :
    (R₁.singletonPseudofunctor.comp R₁.repPseudofunctor).comp
        hF.generatorPseudofunctor.toPseudofunctor =
      hF.generatorPseudofunctor.toPseudofunctor.comp
        (R₂.singletonPseudofunctor.comp R₂.repPseudofunctor) := by
  rw [R₁.singletonPseudofunctor_comp_repPseudofunctor,
    R₂.singletonPseudofunctor_comp_repPseudofunctor, Pseudofunctor.id_comp,
    Pseudofunctor.comp_id]

include hF in
/-- Recursive reduction followed by singleton inclusion commutes with the induced strict
`2`-functor on path bicategories, as an equality of pseudofunctors. -/
theorem repPseudofunctor_comp_singletonPseudofunctor_naturality :
    (R₁.repPseudofunctor.comp R₁.singletonPseudofunctor).comp
        F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor =
      F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.comp
        (R₂.repPseudofunctor.comp R₂.singletonPseudofunctor) := by
  simpa only [Pseudofunctor.comp_assoc] using
    hF.repPseudofunctor_comp_of_comp_eq hF.singletonPseudofunctor_naturality.symm

include hF in
/-- Postcomposing the recursive comparison strong transformation `R₁.repComparisonStrongTrans`
with the induced strict `2`-functor on path bicategories agrees heterogeneously with
precomposing `R₂.repComparisonStrongTrans`. -/
theorem whiskerRight_repComparisonStrongTrans_heq_whiskerLeft :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.whiskerRight
          R₁.repComparisonStrongTrans)
      (F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.whiskerLeft
        R₂.repComparisonStrongTrans) := by
  let M := F.toStrictDoubleFunctor.mapHorizontalBicategory
  have hsrc : (Pseudofunctor.id D₁.HorizontalBicategory).comp M.toPseudofunctor =
      M.toPseudofunctor.comp (Pseudofunctor.id D₂.HorizontalBicategory) :=
    (Pseudofunctor.id_comp _).trans (Pseudofunctor.comp_id _).symm
  refine Pseudofunctor.StrongTrans.hext hsrc
    hF.repPseudofunctor_comp_singletonPseudofunctor_naturality
    (fun a ↦ heq_of_eq (M.map_id a)) fun {a b} p ↦ ?_
  rw [Pseudofunctor.whiskerRight_naturality_def,
    Pseudofunctor.whiskerLeft_naturality,
    StrictDoubleCategory.HorizontalRepresentation.repComparisonStrongTrans_naturality,
    StrictDoubleCategory.HorizontalRepresentation.repComparisonStrongTrans_naturality]
  rw [StrictDoubleCategory.HorizontalRepresentation.repComparisonNaturality_def,
    StrictDoubleCategory.HorizontalRepresentation.repComparisonNaturality_def]
  have h₁ := M.toStrictlyUnitaryPseudofunctor.mapComp_symm_trans_map₂Iso_trans_mapComp_heq
    (R₁.repIso p.edge)
  have h₂ := rightUnitor_trans_iso_trans_leftUnitor_symm_congr_heq
    rfl (hF.map_rep_toPath_eq p) (hF.map₂Iso_repIso_heq p)
  exact h₁.trans h₂

include hF in
/-- Postcomposing the counit strong transformation `R₁.pathBiequivalence.counitEquiv.hom`
with the induced strict `2`-functor on path bicategories agrees heterogeneously with
precomposing `R₂.pathBiequivalence.counitEquiv.hom`. -/
theorem whiskerRight_pathBiequivalence_counitEquiv_hom_heq_whiskerLeft :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.whiskerRight
          R₁.pathBiequivalence.counitEquiv.hom)
      (F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.whiskerLeft
        R₂.pathBiequivalence.counitEquiv.hom) := by
  let M := F.toStrictDoubleFunctor.mapHorizontalBicategory
  have htg : (Pseudofunctor.id D₁.HorizontalBicategory).comp M.toPseudofunctor =
      M.toPseudofunctor.comp (Pseudofunctor.id D₂.HorizontalBicategory) :=
    (Pseudofunctor.id_comp _).trans (Pseudofunctor.comp_id _).symm
  refine Pseudofunctor.StrongTrans.hext hF.repPseudofunctor_comp_singletonPseudofunctor_naturality
    htg (fun a ↦ heq_of_eq (M.map_id a)) fun {a b} p ↦ ?_
  rw [Pseudofunctor.whiskerRight_naturality_def,
    Pseudofunctor.whiskerLeft_naturality,
    StrictDoubleCategory.HorizontalRepresentation.pathBiequivalence_counitEquiv_hom_naturality_eq,
    StrictDoubleCategory.HorizontalRepresentation.pathBiequivalence_counitEquiv_hom_naturality_eq]
  have h₁ := M.toStrictlyUnitaryPseudofunctor.mapComp_symm_trans_map₂Iso_trans_mapComp_heq
    (R₁.repIso p.edge).symm
  have h₂ := rightUnitor_trans_iso_trans_leftUnitor_symm_congr_heq
    (hF.map_rep_toPath_eq p) rfl (hF.map₂Iso_repIso_symm_heq p)
  exact h₁.trans h₂

omit hF in
private theorem pathBiequivalence_counitEquiv_unit_as_app_heq (F : ImplicitDoubleFunctor D₁ D₂)
    (R₁ : D₁.HorizontalRepresentation) (R₂ : D₂.HorizontalRepresentation)
    (a : D₁.HorizontalBicategory) :
    HEq (((F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.postcomposition
          D₁.HorizontalBicategory).mapEquivalence
            R₁.pathBiequivalence.counitEquiv).unit.hom.as.app a)
      (((F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.precomposition
        D₂.HorizontalBicategory).mapEquivalence
          R₂.pathBiequivalence.counitEquiv).unit.hom.as.app a) := by
  let M := F.toStrictDoubleFunctor.mapHorizontalBicategory
  simp only [Pseudofunctor.postcomposition_mapEquivalence_unit_hom_as_app,
    Pseudofunctor.precomposition_mapEquivalence_unit_hom_as_app,
    StrictDoubleCategory.HorizontalRepresentation.pathBiequivalence_counitEquiv_unit_hom_as_app]
  exact M.toStrictlyUnitaryPseudofunctor.mapId_inv_comp_map₂_rightUnitor_inv_comp_mapComp_hom_heq a

omit hF in
private theorem pathBiequivalence_counitEquiv_counit_as_app_heq (F : ImplicitDoubleFunctor D₁ D₂)
    (R₁ : D₁.HorizontalRepresentation) (R₂ : D₂.HorizontalRepresentation)
    (a : D₁.HorizontalBicategory) :
    HEq (((F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.postcomposition
          D₁.HorizontalBicategory).mapEquivalence
            R₁.pathBiequivalence.counitEquiv).counit.hom.as.app a)
      (((F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.precomposition
        D₂.HorizontalBicategory).mapEquivalence
          R₂.pathBiequivalence.counitEquiv).counit.hom.as.app a) := by
  let M := F.toStrictDoubleFunctor.mapHorizontalBicategory
  simp only [Pseudofunctor.postcomposition_mapEquivalence_counit_hom_as_app,
    Pseudofunctor.precomposition_mapEquivalence_counit_hom_as_app,
    StrictDoubleCategory.HorizontalRepresentation.pathBiequivalence_counitEquiv_counit_hom_as_app]
  exact M.toStrictlyUnitaryPseudofunctor.mapComp_inv_comp_map₂_rightUnitor_hom_comp_mapId_hom_heq a

include hF in
/-- Postcomposing the counit adjoint equivalence `R₁.pathBiequivalence.counitEquiv` with
postcomposition along the induced strict `2`-functor on path bicategories agrees
heterogeneously with precomposing `R₂.pathBiequivalence.counitEquiv`. -/
theorem pathBiequivalence_counitEquiv_naturality :
    HEq ((F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.postcomposition
          D₁.HorizontalBicategory).mapEquivalence R₁.pathBiequivalence.counitEquiv)
      ((F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.precomposition
        D₂.HorizontalBicategory).mapEquivalence R₂.pathBiequivalence.counitEquiv) := by
  let M := F.toStrictDoubleFunctor.mapHorizontalBicategory
  have hsrc := hF.repPseudofunctor_comp_singletonPseudofunctor_naturality
  have htg : (Pseudofunctor.id D₁.HorizontalBicategory).comp M.toPseudofunctor =
      M.toPseudofunctor.comp (Pseudofunctor.id D₂.HorizontalBicategory) :=
    (Pseudofunctor.id_comp _).trans (Pseudofunctor.comp_id _).symm
  refine Bicategory.Equivalence.hext hsrc htg
    hF.whiskerRight_pathBiequivalence_counitEquiv_hom_heq_whiskerLeft
    hF.whiskerRight_repComparisonStrongTrans_heq_whiskerLeft ?_ ?_
  · refine Pseudofunctor.StrongTrans.iso_hext hsrc hsrc (congr_arg_heq (fun K ↦ 𝟙 K) hsrc)
      (Bicategory.comp_heq hsrc htg hsrc
        hF.whiskerRight_pathBiequivalence_counitEquiv_hom_heq_whiskerLeft
        hF.whiskerRight_repComparisonStrongTrans_heq_whiskerLeft)
      (pathBiequivalence_counitEquiv_unit_as_app_heq F R₁ R₂)
  · refine Pseudofunctor.StrongTrans.iso_hext htg htg
      (Bicategory.comp_heq htg hsrc htg hF.whiskerRight_repComparisonStrongTrans_heq_whiskerLeft
        hF.whiskerRight_pathBiequivalence_counitEquiv_hom_heq_whiskerLeft)
      (congr_arg_heq (fun K ↦ 𝟙 K) htg)
      (pathBiequivalence_counitEquiv_counit_as_app_heq F R₁ R₂)

include hF in
/-- Postcomposing the unit adjoint equivalence `R₁.pathBiequivalence.unitEquiv` with the induced
strict `2`-functor on generator bicategories agrees heterogeneously with precomposing
`R₂.pathBiequivalence.unitEquiv`. -/
theorem pathBiequivalence_unitEquiv_naturality :
    HEq ((hF.generatorPseudofunctor.toPseudofunctor.postcomposition
          R₁.GeneratorBicategory).mapEquivalence R₁.pathBiequivalence.unitEquiv)
      ((hF.generatorPseudofunctor.toPseudofunctor.precomposition
        R₂.GeneratorBicategory).mapEquivalence R₂.pathBiequivalence.unitEquiv) :=
  ((hF.generatorPseudofunctor.toPseudofunctor.postcomposition
      R₁.GeneratorBicategory).mapEquivalence_congr_heq rfl
    R₁.singletonPseudofunctor_comp_repPseudofunctor
    R₁.pathBiequivalence_unitEquiv_heq_id).trans
    ((hF.generatorPseudofunctor.toStrictlyUnitaryPseudofunctor
        |>.postcomposition_mapEquivalence_id_heq_precomposition_mapEquivalence_id).trans
      ((hF.generatorPseudofunctor.toPseudofunctor.precomposition
          R₂.GeneratorBicategory).mapEquivalence_congr_heq rfl
        R₂.singletonPseudofunctor_comp_repPseudofunctor
        R₂.pathBiequivalence_unitEquiv_heq_id).symm)

end ImplicitDoubleFunctor.PreservesHorizontalRepresentation

namespace RepresentedImplicitDoubleFunctor

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {V₂ : Quiver.{v₂} O₂}
  {D₁ : ImplicitDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : ImplicitDoubleCategory.{s₂} O₂ H₂ V₂}
  {R₁ : D₁.Representation} {R₂ : D₂.Representation}

/-- Horizontal recursive comparison `repComparisonStrongTrans` commutes with a represented
implicit double functor. -/
theorem horizontal_whiskerRight_repComparisonStrongTrans_heq_whiskerLeft
    (F : RepresentedImplicitDoubleFunctor R₁ R₂) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.whiskerRight
          R₁.horizontal.repComparisonStrongTrans)
      (F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.whiskerLeft
        R₂.horizontal.repComparisonStrongTrans) :=
  F.horizontal.whiskerRight_repComparisonStrongTrans_heq_whiskerLeft

/-- Horizontal unit adjoint equivalence `pathBiequivalence.unitEquiv` commutes with a
represented implicit double functor. -/
theorem horizontal_pathBiequivalence_unitEquiv_naturality
    (F : RepresentedImplicitDoubleFunctor R₁ R₂) :
    HEq ((F.horizontalGeneratorPseudofunctor.toPseudofunctor.postcomposition
          R₁.horizontal.GeneratorBicategory).mapEquivalence
          R₁.horizontal.pathBiequivalence.unitEquiv)
      ((F.horizontalGeneratorPseudofunctor.toPseudofunctor.precomposition
        R₂.horizontal.GeneratorBicategory).mapEquivalence
        R₂.horizontal.pathBiequivalence.unitEquiv) :=
  F.horizontal.pathBiequivalence_unitEquiv_naturality

/-- Horizontal counit adjoint equivalence `pathBiequivalence.counitEquiv` commutes with a
represented implicit double functor. -/
theorem horizontal_pathBiequivalence_counitEquiv_naturality
    (F : RepresentedImplicitDoubleFunctor R₁ R₂) :
    HEq ((F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.postcomposition
          D₁.HorizontalBicategory).mapEquivalence R₁.horizontal.pathBiequivalence.counitEquiv)
      ((F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.precomposition
        D₂.HorizontalBicategory).mapEquivalence R₂.horizontal.pathBiequivalence.counitEquiv) :=
  F.horizontal.pathBiequivalence_counitEquiv_naturality

/-- Vertical recursive comparison `repComparisonStrongTrans` commutes with a represented
implicit double functor. -/
theorem vertical_whiskerRight_repComparisonStrongTrans_heq_whiskerLeft
    (F : RepresentedImplicitDoubleFunctor R₁ R₂) :
    HEq (F.toStrictDoubleFunctor.transpose.mapHorizontalBicategory.toPseudofunctor.whiskerRight
          R₁.vertical.repComparisonStrongTrans)
      (F.toStrictDoubleFunctor.transpose.mapHorizontalBicategory.toPseudofunctor.whiskerLeft
        R₂.vertical.repComparisonStrongTrans) := by
  simpa only [ImplicitDoubleFunctor.transpose_toStrictDoubleFunctor] using
    F.vertical.whiskerRight_repComparisonStrongTrans_heq_whiskerLeft

/-- Vertical unit adjoint equivalence `pathBiequivalence.unitEquiv` commutes with a
represented implicit double functor. -/
theorem vertical_pathBiequivalence_unitEquiv_naturality
    (F : RepresentedImplicitDoubleFunctor R₁ R₂) :
    HEq ((F.verticalGeneratorPseudofunctor.toPseudofunctor.postcomposition
          R₁.vertical.GeneratorBicategory).mapEquivalence
          R₁.vertical.pathBiequivalence.unitEquiv)
      ((F.verticalGeneratorPseudofunctor.toPseudofunctor.precomposition
        R₂.vertical.GeneratorBicategory).mapEquivalence
        R₂.vertical.pathBiequivalence.unitEquiv) :=
  F.vertical.pathBiequivalence_unitEquiv_naturality

/-- Vertical counit adjoint equivalence `pathBiequivalence.counitEquiv` commutes with a
represented implicit double functor. -/
theorem vertical_pathBiequivalence_counitEquiv_naturality
    (F : RepresentedImplicitDoubleFunctor R₁ R₂) :
    HEq ((F.toStrictDoubleFunctor.transpose.mapHorizontalBicategory.toPseudofunctor.postcomposition
          D₁.transpose.HorizontalBicategory).mapEquivalence
          R₁.vertical.pathBiequivalence.counitEquiv)
      ((F.toStrictDoubleFunctor.transpose.mapHorizontalBicategory.toPseudofunctor.precomposition
        D₂.transpose.HorizontalBicategory).mapEquivalence
        R₂.vertical.pathBiequivalence.counitEquiv) := by
  simpa only [ImplicitDoubleFunctor.transpose_toStrictDoubleFunctor] using
    F.vertical.pathBiequivalence_counitEquiv_naturality

end RepresentedImplicitDoubleFunctor

end TauCeti
