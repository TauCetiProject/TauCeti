/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Basic
import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Reduction
import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Singleton
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Path.Comparison
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Postcomposition
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# Naturality of the generator/path comparison

A representation-preserving implicit double functor commutes with the strong
transformation comparing a path with its representing singleton. Thus the comparison
in the generator/path biequivalence is natural on complete strong transformations,
including their naturality isomorphisms, rather than only on individual hom-categories.
Identity composition identifies the source pseudofunctors, while naturality of
singleton inclusion and recursive reduction identifies the target pseudofunctors.
Heterogeneous equality compares the resulting strong transformations.
This is the inverse counit transformation of `HorizontalRepresentation.pathBiequivalence`.

Only a horizontal representation is needed. Transposition gives the vertical result,
and no strictness of the represented generator bicategories is assumed.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Proposition 2.7 and Remark 3.5.
-/

public section

universe s₁ s₂ u₁ u₂ h₁ h₂ v₁ v₂

namespace TauCeti.ImplicitDoubleFunctor.PreservesHorizontalRepresentation

open CategoryTheory StrictDoubleCategory CategoryTheory.Bicategory

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {V₂ : Quiver.{v₂} O₂}
  {D₁ : ImplicitDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : ImplicitDoubleCategory.{s₂} O₂ H₂ V₂}
  {F : ImplicitDoubleFunctor D₁ D₂}
  {R₁ : D₁.HorizontalRepresentation} {R₂ : D₂.HorizontalRepresentation}
  (hF : F.PreservesHorizontalRepresentation R₁ R₂)

include hF in
/-- Mapping a path reduced to a singleton agrees with reducing its image to a singleton,
including the unit and composition comparisons of the two composite pseudofunctors. -/
theorem repPseudofunctor_comp_singletonPseudofunctor_naturality :
    (R₁.repPseudofunctor.comp R₁.singletonPseudofunctor).comp
        F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor =
      F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.comp
        (R₂.repPseudofunctor.comp R₂.singletonPseudofunctor) := by
  rw [Pseudofunctor.comp_assoc]
  exact hF.repPseudofunctor_comp_of_comp_eq (hF.singletonPseudofunctor_naturality.symm)

include hF in
/-- The forward naturality 2-cell of the path comparison is preserved, with the composition
comparisons inserted by postcomposition. This includes empty and singleton paths. -/
theorem repComparisonStrongTrans_naturality_hom
    {a b : D₁.HorizontalBicategory} (p : a ⟶ b) :
    HEq ((F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.whiskerRight
        R₁.repComparisonStrongTrans).naturality p).hom
      ((F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.whiskerLeft
        R₂.repComparisonStrongTrans).naturality p).hom := by
  let P := F.toStrictDoubleFunctor.mapHorizontalBicategory
  rw [Pseudofunctor.whiskerRight_naturality, Pseudofunctor.whiskerRightNaturality_hom,
    Pseudofunctor.whiskerLeft_naturality, R₁.repComparisonStrongTrans_naturality,
    R₂.repComparisonStrongTrans_naturality]
  -- Re-elaborate the composite object maps as the original path objects before
  -- simplifying transports; otherwise semireducible wrappers obscure the hom-category.
  change HEq
    ((P.mapComp p (𝟙 b)).inv ≫
      P.map₂ ((R₁.repComparisonNaturality p).hom) ≫
        (P.mapComp (𝟙 a)
          (⟨@Quiver.Hom.toPath O₁ H₁ _ _ (R₁.rep p.edge)⟩ : a ⟶ b)).hom)
    ((R₂.repComparisonNaturality (P.map p)).hom)
  rw [Pseudofunctor.mapComp_id_right_inv, Pseudofunctor.mapComp_id_left_hom]
  simp only [HorizontalRepresentation.repComparisonNaturality_hom, P.map₂_comp,
    Category.assoc, PrelaxFunctor.map₂_inv_hom_assoc]
  simp only [StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso, eqToIso.hom, eqToIso.inv,
    Strict.rightUnitor_eqToIso, Strict.leftUnitor_eqToIso,
    whiskerLeft_eqToHom, eqToHom_whiskerRight,
    heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  simp only [eqToHom_trans, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  rw [StrictDoubleFunctor.mapHorizontalBicategory_map₂]
  have h := congrArg Iso.hom (hF.map_repIso p.edge)
  simp only [Functor.mapIso_hom, Iso.trans_hom, eqToIso.hom] at h
  exact (heq_of_eq h).trans (comp_eqToHom_heq _ _)

include hF in
/-- The path comparison commutes with a representation-preserving double functor as a
complete strong transformation. Identity composition identifies the sources, and
naturality of reduction and singleton inclusion identifies the targets.
Heterogeneous equality compares the resulting transformations. -/
theorem repComparisonStrongTrans_naturality :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.whiskerRight
        R₁.repComparisonStrongTrans)
      (F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.whiskerLeft
        R₂.repComparisonStrongTrans) := by
  apply Pseudofunctor.StrongTrans.hext
  · rw [Pseudofunctor.id_comp, Pseudofunctor.comp_id]
  · exact hF.repPseudofunctor_comp_singletonPseudofunctor_naturality
  · intro a
    simp only [Pseudofunctor.whiskerRight_app, Pseudofunctor.whiskerLeft_app,
      HorizontalRepresentation.repComparisonStrongTrans_app]
    exact heq_of_eq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map_id a)
  · exact hF.repComparisonStrongTrans_naturality_hom

end TauCeti.ImplicitDoubleFunctor.PreservesHorizontalRepresentation
