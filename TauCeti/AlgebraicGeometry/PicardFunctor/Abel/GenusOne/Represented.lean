/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.GenusOne.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Represented
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.GroupScheme.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Integral.FieldPoints
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Geometrically.Integral
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Finite
import TauCeti.AlgebraicGeometry.Curves.Picard.Smooth
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.CategoryTheory.Monoidal.Cartesian.Grp.RepresentableBy
import TauCeti.CategoryTheory.Yoneda

/-!
# The represented Abel–Jacobi isomorphism in genus one

For a pointed smooth proper geometrically connected curve of genus one over a field, the
Abel–Jacobi morphism into a representative of the degree-zero Picard fppf sheaf is an
isomorphism if the representative is normal or locally of finite type over the field.

## Main results

* `exists_comp_abelJacobi_eq_of_genus_le_one`: a field-valued point lifts along Abel–Jacobi over any
  base scheme if its fibre has genus at most one.
* `isIso_abelJacobi_of_genus_eq_one`: the normal representative case.
* `isIso_abelJacobi_of_genus_eq_one_of_locallyOfFiniteType`: the representative locally of
  finite type case.

## References

* J. S. Milne, *Jacobian Varieties*, Section 2.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite Module
open scoped TauCeti.AlgebraicGeometry.PullbackFirstProjection
  TauCeti.AlgebraicGeometry.FieldValuedPullback

universe u

namespace TauCeti.AlgebraicGeometry

/-- A field-valued point of a degree-zero Picard representative lifts through the Abel–Jacobi
morphism if the fibre over its image in the base has genus at most one. -/
theorem exists_comp_abelJacobi_eq_of_genus_le_one {S X : Scheme.{u}} (f : X ⟶ S)
    [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S) {J : Over S}
    (hPic : ((relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy J)
    {K : Type u} [Field K] (y : Spec (.of K) ⟶ J.left)
    (hg : finrank K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (pullback (y ≫ J.hom) f)).obj 1) ≤ 1) :
    ∃ x : Spec (.of K) ⟶ X, x ≫ (abelJacobi f hx₀ hPic).left = y := by
  let q : Over.mk (y ≫ J.hom) ⟶ J := Over.homMk y rfl
  obtain ⟨x, hx⟩ :=
    (Functor.RepresentableBy.uliftYoneda (Over.mk f)).exists_comp_eq_of_homEquiv_comp
      hPic (abelJacobiMapToPicZeroFppf f hx₀) (abelJacobi f hx₀ hPic)
      (fun x ↦ by
        rw [Functor.RepresentableBy.uliftYoneda_homEquiv_apply]
        exact homEquiv_comp_abelJacobi f hx₀ hPic x) q
      (abelJacobiMapToPicZeroFppf_app_surjective_of_genus_le_one f hx₀ (y ≫ J.hom) hg)
  exact ⟨x.left, congrArg (fun z ↦ z.left) hx⟩

variable {k : Type u} [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]

local notation "f" => (X ↘ Spec (CommRingCat.of k))

variable {x₀ : Spec (.of k) ⟶ X} (hx₀ : x₀ ≫ (X ↘ Spec (.of k)) = 𝟙 _)

variable {J : Over (Spec (.of k))}
  (hPic : ((relativePicardDegreeZeroFppfSheaf (X ↘ Spec (.of k))).obj ⋙
    forget AddCommGrpCat).RepresentableBy J)

/-- For a pointed smooth proper geometrically connected curve of genus one over a field,
the Abel–Jacobi map to any normal degree-zero Picard representative is an
isomorphism. -/
theorem isIso_abelJacobi_of_genus_eq_one [IsNormalScheme J.left]
    (hg : finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 1) :
    IsIso (abelJacobi f hx₀ hPic).left := by
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton f
  have : IsIntegral (Over.mk f).left := inferInstanceAs (IsIntegral X)
  have := QuasiCompact.compactSpace_of_compactSpace f
  have := quasiSeparatedSpace_of_quasiSeparated f
  have hgenus (K : Type u) [Field K] (ξ : Spec (.of K) ⟶ Spec (.of k)) :
      finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (pullback ξ f)).obj 1) = 1 :=
    (finrank_cohomology_trivial_pullback k K ξ 1).trans hg
  let := CommGrpObj.ofRepresentableBy J _ hPic.toMultiplicative
  have : IsSeparated J.hom := isSeparated_of_grpObj J
  have := isFinite_abelJacobi f hx₀ hPic fun K _ ξ ↦
    Module.nontrivial_of_finrank_eq_succ (hgenus K ξ)
  exact (abelJacobi f hx₀ hPic).left.isIso_of_isIntegralHom_of_fieldValuedPoint_lifts
    (fun K _ y ↦ exists_comp_abelJacobi_eq_of_genus_le_one f hx₀ hPic y (hgenus K (y ≫ J.hom)).le)

/-- For a pointed smooth proper geometrically connected genus-one curve over a field, the
Abel–Jacobi morphism to a degree-zero Picard representative locally of finite type
is an isomorphism. -/
theorem isIso_abelJacobi_of_genus_eq_one_of_locallyOfFiniteType
    [LocallyOfFiniteType J.hom]
    (hg : finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 1) :
    IsIso (abelJacobi f hx₀ hPic).left := by
  let D := hPic.ofIso (relativePicardDegreeZeroFppfSheafIso f)
  let : HasPicardComponent f 0 := D.isRepresentable
  let e := D.uniqueUpToIso (picardComponentRepresentableBy f 0)
  have hcomp : e.inv.left ≫ J.hom = (picardComponent f 0).hom := Over.w e.inv
  have : LocallyOfFiniteType (picardComponent f 0).hom := hcomp ▸ inferInstance
  have : Smooth (picardComponent f 0).hom := smooth_picardComponent_zero_of_geometricallyConnected f
  have he : e.hom.left ≫ (picardComponent f 0).hom = J.hom := Over.w e.hom
  have : Smooth J.hom := he ▸ inferInstance
  have : IsRegular J.left := IsRegular.of_smooth J.hom
  exact isIso_abelJacobi_of_genus_eq_one X hx₀ hPic hg

end TauCeti.AlgebraicGeometry
