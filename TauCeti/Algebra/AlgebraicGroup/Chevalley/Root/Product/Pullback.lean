/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Product.ClosedImmersion

/-!
# Pullback of functions along an ordered root product

Let `G_D` be the group scheme over `ℤ` of a Chevalley datum `D`. For a list `l` of roots, ordered
multiplication of the root subgroups along `l` is a morphism from an affine space to `G_D`, with one
coordinate for each distinct root in `l`. This file describes the pullback of functions along it, as
a map from the coordinate ring of `G_D` to a polynomial ring over `ℤ`.

The map `TauCeti.DynkinType.ChevalleyDatum.rootProductCoordinateMap` is the pullback of functions on
the ambient `GLₙ`. It is the restriction of functions to `G_D` followed by the map here, which is
therefore surjective for distinct roots of positive degree.

## Main declarations

* `TauCeti.DynkinType.ChevalleyDatum.rootProductPullback`: pullback of functions on `G_D` along an
  ordered product of root subgroups.
* `TauCeti.DynkinType.ChevalleyDatum.mulEquiv_comp_rootProductPullback`: its specializations are the
  ordered products of root elements.
* `TauCeti.DynkinType.ChevalleyDatum.rootProductPullback_surjective`: it is surjective for distinct
  roots of positive degree.
* `TauCeti.DynkinType.ChevalleyDatum.spec_map_rootProductPullback`: its spectrum is ordered
  multiplication.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 3, Lemma 17.
* J. C. Jantzen, *Representations of Algebraic Groups*, II.1.
-/

public section

open AlgebraicGeometry CategoryTheory WithConv

namespace TauCeti.DynkinType.ChevalleyDatum

noncomputable section

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- The pullback of functions on `G_D` along the ordered product of the root subgroups of the list
`l`: evaluation at the ordered product of the root elements with variables as parameters. There is
one independent variable for each distinct root in `l`, and repeated occurrences of a root use the
same variable. -/
def rootProductPullback (l : List (Fin t.numRoots)) :
    D.coordinateHopfAlgebra →ₐ[ℤ] MvPolynomial {γ // γ ∈ l} ℤ :=
  ((D.pointsPresentation _).mulEquiv (A := CommAlgCat.of ℤ (MvPolynomial {γ // γ ∈ l} ℤ)).symm
    (l.map fun γ ↦ D.rootSubgroupPoints γ _
      (Multiplicative.ofAdd (t.universalRootParameter l γ))).prod).ofConv

/-- The specializations of the pullback along an ordered product are the ordered products with the
specialized parameters. -/
-- With plain `simp` this lemma never applies.
@[simp↓]
theorem mulEquiv_comp_rootProductPullback (l : List (Fin t.numRoots)) {A : Type*} [CommRing A]
    [Algebra ℤ A] (f : MvPolynomial {γ // γ ∈ l} ℤ →ₐ[ℤ] A) :
    (D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)
        (toConv (f.comp (D.rootProductPullback l))) =
      (l.map fun γ ↦ D.rootSubgroupPoints γ A
        (Multiplicative.ofAdd (f (t.universalRootParameter l γ)))).prod := by
  rw [GeneralLinear.IntegralPointsPresentation.mulEquiv_toConv_comp
      (A := CommAlgCat.of ℤ (MvPolynomial {γ // γ ∈ l} ℤ)) (D.pointsPresentation _),
    rootProductPullback, toConv_ofConv, MulEquiv.apply_symm_apply, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun γ _ ↦ D.map_rootSubgroupPoints _ γ _)

/-- The pullback along an ordered product sends the universal matrix of `G_D` to the matrix of the
universal ordered product. -/
@[simp↓]
theorem map_rootProductPullback_coordinateMatrix (l : List (Fin t.numRoots)) :
    D.coordinateMatrix.map (D.rootProductPullback l) = D.universalRootProduct l := by
  have h := D.mulEquiv_comp_rootProductPullback l (AlgHom.id ℤ _)
  rw [AlgHom.id_comp] at h
  rw [D.map_coordinateMatrix, h, universalRootProduct_def]
  simpa [Function.comp_def] using map_list_prod ((Units.coeHom _).comp (Subgroup.subtype _))
    (l.map fun γ ↦ D.rootSubgroupPoints γ _ (Multiplicative.ofAdd (t.universalRootParameter l γ)))

/-- The pullback along an ordered product of functions on the ambient `GLₙ` is the restriction to
`G_D` followed by the pullback of functions on `G_D`. -/
@[simp]
theorem rootProductPullback_comp_mkₐ (l : List (Fin t.numRoots)) :
    (D.rootProductPullback l).comp (Ideal.Quotient.mkₐ ℤ _) = D.rootProductCoordinateMap l := by
  apply GeneralLinear.coordinateHopfAlgebra_algHom_ext
  intro i j
  have h := congrFun (congrFun (D.map_rootProductPullback_coordinateMatrix l) i) j
  rw [← rootProductCoordinateMap_genericMatrix] at h
  simpa only [coordinateMatrix_def, Matrix.map_apply, GeneralLinear.genericMatrix_apply,
    AlgHom.comp_apply] using h

/-- The pullback along an ordered product of distinct roots of positive degree is surjective: the
root coordinates are functions on `G_D`. -/
theorem rootProductPullback_surjective {l : List (Fin t.numRoots)} (hl : l.Nodup)
    (degree : (Fin t.rank → ℤ) →+ ℚ)
    (hdegree : ∀ γ ∈ l, 0 < degree ((t.simplyConnectedRootDatum ht).root γ)) :
    Function.Surjective (D.rootProductPullback l) := by
  have h := D.rootProductCoordinateMap_surjective hl degree hdegree
  rw [← rootProductPullback_comp_mkₐ, AlgHom.coe_comp] at h
  exact h.of_comp

/-- The spectrum of the pullback of functions is the universal parameter point followed by ordered
multiplication. -/
theorem spec_map_rootProductPullback (l : List (Fin t.numRoots)) :
    Spec.map (CommRingCat.ofHom (D.rootProductPullback l).toRingHom) ≫
      eqToHom D.groupScheme_X_left.symm =
        (t.rootProductParametersPoint l ≫ D.rootProduct l).left := by
  have hι : eqToHom D.groupScheme_X_left.symm ≫ D.groupSchemeι.hom.hom.left =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mkₐ ℤ _).toRingHom) ≫
        eqToHom (GeneralLinear.groupScheme_X_left ℤ D.dim).symm := by
    rw [groupSchemeι_def, UniversalEnvelopingAlgebra.kostantToralGroupSchemeι_def,
      Grp.comp_hom_hom, Over.comp_left, DiagonalizableGroup.eqToHom_hom_hom_left,
      CommHopfAlgCat.quotientSpecι_hom_hom, CommHopfAlgCat.hom_mkQuotient,
      Bialgebra.Quotient.mkBialgHom_toAlgHom]
    -- `D.groupScheme` is by definition the spectrum of its coordinate ring.
    exact Category.id_comp _
  have hc : CommRingCat.ofHom (D.rootProductCoordinateMap l).toRingHom =
      CommRingCat.ofHom (Ideal.Quotient.mkₐ ℤ _).toRingHom ≫
        CommRingCat.ofHom (D.rootProductPullback l).toRingHom := by
    simp only [← rootProductPullback_comp_mkₐ, AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom,
      CommRingCat.ofHom_comp]
  have h := D.spec_map_rootProductCoordinateMap l
  rw [← Category.assoc (t.rootProductParametersPoint l), hc, Spec.map_comp, Category.assoc,
    ← hι] at h
  exact (cancel_mono D.groupSchemeι.hom.hom.left).mp ((Category.assoc _ _ _).trans h)

end

end TauCeti.DynkinType.ChevalleyDatum
