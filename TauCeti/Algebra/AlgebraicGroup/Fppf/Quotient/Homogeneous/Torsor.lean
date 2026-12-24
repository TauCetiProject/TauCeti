/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Basic
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Torsor

/-!
# Homogeneous quotient projections are torsors

For an affine group `G` and any closed subgroup `N`, the fppf homogeneous quotient
projection has kernel pair `G × N`, with maps `(g, n) ↦ g` and `(g, n) ↦ gn`.
Together with local surjectivity, this says that `G → G/N` is an `N`-torsor.
Normality is unnecessary: the quotient is a sheaf of sets, and need not be a group.

This identifies the fibers needed when realizing a homogeneous quotient as the orbit
of a line with stabilizer `N`. It does not assert representability of that orbit.
The base ring, ambient group, subgroup, and value algebras may all be nonreduced.
On sections, the fibres of `fppfHomogeneousQuotientProjection` are the left cosets
(`fppfHomogeneousQuotientProjection_app_eq_iff`).

The map `(g, n) ↦ gn` is `TauCeti.rightTranslationAlong` of the inclusion of `N`, and the product
comparison is `TauCeti.CommHopfAlgCat.fppfQuotientTorsorProductIso`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §5, homogeneous spaces and quotient sheaves.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §14.
-/

public section

open _root_.CommHopfAlgCat _root_.CommHopfAlgCat.Hom

open CategoryTheory Opposite
open CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace CommHopfAlgCat

open TauCeti TauCeti.CommHopfAlgCat

universe u

variable {R : Type u} [CommRing R]
variable (H : _root_.CommHopfAlgCat.{u} R) (I : HopfIdeal R H)

/-- The coset projection has kernel pair `G × N`, even for a nonnormal subgroup. -/
theorem isPullback_homogeneousQuotientPresheafTorsor :
    IsPullback
      (CartesianMonoidalCategory.fst _ _)
      (rightTranslationAlong (quotientSubgroupPointsPresheafGrpInclusion H I).hom.hom)
      (eqToHom ((pointsPresheafGrp_X_eq H).trans
        (pointsGroupPresheaf_ulift_forget_eq_pointsPresheaf_ulift H)) ≫
          homogeneousQuotientPresheafProjection H I)
      (eqToHom ((pointsPresheafGrp_X_eq H).trans
        (pointsGroupPresheaf_ulift_forget_eq_pointsPresheaf_ulift H)) ≫
          homogeneousQuotientPresheafProjection H I) := by
  -- The transport `eqToHom` is between two presentations of the lifted points presheaf that agree
  -- by definition, so at every `A` it is the identity.
  have happ (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ) (g : HopfAlgebra.points (R := R) (H := H) A.unop.unop) :
      (eqToHom ((pointsPresheafGrp_X_eq H).trans
        (pointsGroupPresheaf_ulift_forget_eq_pointsPresheaf_ulift H)) ≫
          homogeneousQuotientPresheafProjection H I).app A (ULift.up g) =
        (homogeneousQuotientPresheafProjection H I).app A (ULift.up g) :=
    rfl
  rw [rightTranslationAlong_quotientSubgroupPointsPresheafGrpInclusion_eq_mulRight]
  refine TauCeti.CategoryTheory.cosetPresheaf.isPullback_fst_mulRight
    (quotientPointsGroupPresheafHom H I) (fun A ↦ quotientPointsHom_injective H I A.unop.unop) _
    fun A g g' ↦ ?_
  -- `rw [happ]` does not match: the lifted points in the goal have the type used by `mulRight`,
  -- which agrees with the type of sections of `(pointsPresheafGrp H).X` only by unfolding.
  refine (Eq.congr (happ A g) (happ A g')).trans ?_
  exact homogeneousQuotientPresheafProjection_eq_iff H I A g g'

/-- The morphism of fppf sheaves from ambient group points to the homogeneous quotient. -/
noncomputable def fppfHomogeneousQuotientSheafProjection :
    (pointsFppfGroupObject H).X ⟶ fppfHomogeneousQuotient H I :=
  eqToHom (pointsFppfGroupObject_X_eq H) ≫
    (presheafToSheaf (CommAlgCat.fppfTopology R) (Type (u + 1))).map
      (eqToHom ((pointsPresheafGrp_X_eq H).trans
        (pointsGroupPresheaf_ulift_forget_eq_pointsPresheaf_ulift H)) ≫
          homogeneousQuotientPresheafProjection H I) ≫
    eqToHom (fppfHomogeneousQuotient_eq H I).symm

/-- On ambient points, the sheaf morphism agrees with the original projection to
the sheafification of the coset presheaf. -/
@[reassoc (attr := simp)]
theorem toSheafify_comp_fppfHomogeneousQuotientSheafProjection :
    toSheafify (CommAlgCat.fppfTopology R) (pointsPresheafGrp H).X ≫
        eqToHom (congrArg
          (fun X : Sheaf (CommAlgCat.fppfTopology R) (Type (u + 1)) ↦ X.obj)
          (pointsFppfGroupObject_X_eq H).symm) ≫
          (fppfHomogeneousQuotientSheafProjection H I).hom =
      eqToHom ((pointsPresheafGrp_X_eq H).trans
        (pointsGroupPresheaf_ulift_forget_eq_pointsPresheaf_ulift H)) ≫
          fppfHomogeneousQuotientProjection H I := by
  rw [fppfHomogeneousQuotientProjection_def]
  simp [fppfHomogeneousQuotientSheafProjection, sheafifyMap, ObjectProperty.eqToHom_hom]

/-- The projection to the fppf homogeneous quotient is an epimorphism of sheaves. -/
instance epi_fppfHomogeneousQuotientSheafProjection :
    Epi (fppfHomogeneousQuotientSheafProjection H I) := by
  let _ (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ) :
      Epi ((homogeneousQuotientPresheafProjection H I).app A) :=
    ConcreteCategory.epi_of_surjective _ (homogeneousQuotientPresheafProjection_surjective H I A)
  have : Epi (homogeneousQuotientPresheafProjection H I) := NatTrans.epi_of_epi_app _
  unfold fppfHomogeneousQuotientSheafProjection
  infer_instance

/-- Every section of `G/N` lifts fppf locally to a section of the ambient group sheaf. -/
theorem isLocallySurjective_fppfHomogeneousQuotientSheafProjection :
    Sheaf.IsLocallySurjective (fppfHomogeneousQuotientSheafProjection H I) := by
  rw [Sheaf.isLocallySurjective_iff_epi']
  infer_instance

/-- The homogeneous quotient projection has torsor kernel pair `G × N` in fppf sheaves. -/
theorem isPullback_fppfHomogeneousQuotientTorsor :
    IsPullback
      (CartesianMonoidalCategory.fst _ _)
      (rightTranslationAlong (quotientSubgroupPointsFppfGrpInclusion H I).hom.hom)
      (fppfHomogeneousQuotientSheafProjection H I)
      (fppfHomogeneousQuotientSheafProjection H I) := by
  let F := presheafToSheaf (CommAlgCat.fppfTopology R) (Type (u + 1))
  have h := (isPullback_homogeneousQuotientPresheafTorsor H I).map F
  apply h.of_iso (fppfQuotientTorsorProductIso H I).symm
    (eqToIso (pointsFppfGroupObject_X_eq H).symm)
    (eqToIso (pointsFppfGroupObject_X_eq H).symm) (eqToIso (fppfHomogeneousQuotient_eq H I).symm)
  · apply (cancel_epi (fppfQuotientTorsorProductIso H I).hom).1
    simpa only [Category.assoc, Iso.symm_hom, Iso.hom_inv_id_assoc, eqToIso.hom] using
      sheafify_pointwiseQuotientTorsorFst H I
  · apply (cancel_epi (fppfQuotientTorsorProductIso H I).hom).1
    simpa only [Category.assoc, Iso.symm_hom, Iso.hom_inv_id_assoc, eqToIso.hom] using
      sheafify_rightTranslationAlong_quotientSubgroupPointsPresheafGrpInclusion H I
  · simp [fppfHomogeneousQuotientSheafProjection, F]
  · simp [fppfHomogeneousQuotientSheafProjection, F]

end CommHopfAlgCat
