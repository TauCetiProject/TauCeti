/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Reduction
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Singleton
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Path.Comparison
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Postcomposition
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import TauCeti.CategoryTheory.Iso.HEq

/-!
# Naturality of the generator/path comparison

A representation-preserving implicit double functor commutes with the strong
transformation comparing a path with its representing singleton. Thus the comparison
in the generator/path biequivalence is natural on complete strong transformations,
including their naturality isomorphisms, rather than only on individual hom-categories.
The statement uses heterogeneous equality to identify the endpoint pseudofunctors
through naturality of singleton inclusion and recursive reduction.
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
theorem repSingletonPseudofunctor_naturality :
    (R₁.repPseudofunctor.comp R₁.singletonPseudofunctor).comp
        F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor =
      F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.comp
        (R₂.repPseudofunctor.comp R₂.singletonPseudofunctor) := by
  rw [Pseudofunctor.comp_assoc, hF.singletonPseudofunctor_naturality,
    ← Pseudofunctor.comp_assoc, hF.repPseudofunctor_naturality, Pseudofunctor.comp_assoc]

include hF in
/-- The naturality isomorphism of the path comparison is preserved, with the composition
comparisons inserted by postcomposition. This includes empty and singleton paths. -/
theorem repComparisonStrongTrans_naturality_iso
    {a b : D₁.HorizontalBicategory} (p : a ⟶ b) :
    HEq ((F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.whiskerRight
        R₁.repComparisonStrongTrans).naturality p)
      ((F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.whiskerLeft
        R₂.repComparisonStrongTrans).naturality p) := by
  let P := F.toStrictDoubleFunctor.mapHorizontalBicategory
  have hp : P.map ((R₁.repPseudofunctor.comp R₁.singletonPseudofunctor).map p) =
      (R₂.repPseudofunctor.comp R₂.singletonPseudofunctor).map (P.map p) :=
    eq_of_heq (congr_arg_heq (fun G : D₁.HorizontalBicategory ⥤ᵖ D₂.HorizontalBicategory ↦
      G.map p) hF.repSingletonPseudofunctor_naturality)
  apply Iso.hext _ _ (congrArg (P.map p ≫ ·) (P.map_id b))
    (congrArg₂ (· ≫ ·) (P.map_id a) hp)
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
  simp only [HorizontalRepresentation.repComparisonNaturality_hom,
    StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.inv, eqToIso.hom,
    P.map₂_comp, Strict.rightUnitor_eqToIso, Strict.leftUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv, PrelaxFunctor.map₂_eqToHom,
    heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  simp only [Category.assoc, eqToHom_trans, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  exact (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff
    rfl (HorizontalGlobular.ext ((F.hMap_toPath (R₁.rep p.edge)).trans
      (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep p.edge))))).2
    ((heq_of_eq (hF.map_repIso_hom p.edge)).trans (DoubleCategoryStruct.Cell.cast_heq ..))

include hF in
/-- The path comparison commutes with a representation-preserving double functor as a
complete strong transformation. Its two endpoint pseudofunctors are identified by
naturality of reduction and singleton inclusion. -/
theorem repComparisonStrongTrans_naturality :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.whiskerRight
        R₁.repComparisonStrongTrans)
      (F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.whiskerLeft
        R₂.repComparisonStrongTrans) := by
  apply Pseudofunctor.StrongTrans.hext
  · rw [Pseudofunctor.id_comp, Pseudofunctor.comp_id]
  · exact hF.repSingletonPseudofunctor_naturality
  · intro a
    exact heq_of_eq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map_id a)
  · exact hF.repComparisonStrongTrans_naturality_iso

end TauCeti.ImplicitDoubleFunctor.PreservesHorizontalRepresentation

namespace TauCeti.RepresentedImplicitDoubleFunctor

open CategoryTheory StrictDoubleCategory

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {V₂ : Quiver.{v₂} O₂}
  {D₁ : ImplicitDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : ImplicitDoubleCategory.{s₂} O₂ H₂ V₂}
  {R₁ : D₁.Representation} {R₂ : D₂.Representation}

/-- A represented double functor preserves the horizontal generator/path comparison
as a complete strong transformation, after identifying its endpoint pseudofunctors. -/
theorem horizontal_repComparisonStrongTrans_naturality
    (F : RepresentedImplicitDoubleFunctor R₁ R₂) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.whiskerRight
        R₁.horizontal.repComparisonStrongTrans)
      (F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.whiskerLeft
        R₂.horizontal.repComparisonStrongTrans) :=
  F.horizontal.repComparisonStrongTrans_naturality

/-- A represented double functor preserves the vertical generator/path comparison.
Vertical globular cells are read from left to right by transposing the double categories. -/
theorem vertical_repComparisonStrongTrans_naturality
    (F : RepresentedImplicitDoubleFunctor R₁ R₂) :
    HEq (F.toStrictDoubleFunctor.transpose.mapHorizontalBicategory.toPseudofunctor.whiskerRight
        R₁.vertical.repComparisonStrongTrans)
      (F.toStrictDoubleFunctor.transpose.mapHorizontalBicategory.toPseudofunctor.whiskerLeft
        R₂.vertical.repComparisonStrongTrans) := by
  simpa only [ImplicitDoubleFunctor.transpose_toStrictDoubleFunctor] using
    F.vertical.repComparisonStrongTrans_naturality

end TauCeti.RepresentedImplicitDoubleFunctor
