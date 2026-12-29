/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.FieldTheory.IsSepClosed
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Nonspecial.Translate
public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.Decomposition
import TauCeti.AlgebraicGeometry.Cohomology.Genus.Family
import TauCeti.AlgebraicGeometry.Hilbert.RelativeDivisor
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.DensePoints
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.PicardFunctor.NonspecialTranslate

/-!
# The Picard scheme of a smooth proper curve over a separably closed field

A smooth proper geometrically connected curve `X` over a separably closed field `k` has a Picard
scheme (`hasPicardScheme_of_isSepClosed`): the relative Picard fppf sheaf of `X` over `k` is
representable. The genus of `X` is arbitrary.

The Picard scheme is glued from translates of the chart of rank-one nonspecial divisors of degree
the genus (`hasPicardScheme_of_hasNonspecialTranslates`). The hypotheses of that theorem hold
because every line bundle on the base change of `X` to a field becomes rank-one nonspecial after a
twist by a line bundle on `X` (`hasNonspecialTranslates_of_isSepClosed`), and because `X` has a
rational point.
The point also makes the relative Picard presheaf an fppf sheaf
(`isIso_relativePicardToFppfSheaf_of_isSepClosed`), so the Picard scheme represents
`T ↦ Pic(X_T) / Pic(T)` itself (`relativePicardGrpPresheafRepresentableBy`).

The degree decomposition of the Picard scheme then represents each `Picᵈ`, and in particular `Pic⁰`,
by an open and closed subscheme: instance search finds `HasPicardComponent f d` from
`hasPicardScheme_of_isSepClosed` and the degree-component instance of
`TauCeti.AlgebraicGeometry.PicardFunctor.Degree.Decomposition`. The chart is smooth of
relative dimension the genus, and hence so are the Picard scheme and each of its degree components
(`smoothOfRelativeDimension_picardScheme_of_isSepClosed`,
`smoothOfRelativeDimension_picardComponent_of_isSepClosed`).

## References

* S. L. Kleiman, *The Picard scheme*, in *FGA Explained*, Theorem 4.8.
* [The Stacks Project, Tag 0B95](https://stacks.math.columbia.edu/tag/0B95)
* J. S. Milne, *Jacobian Varieties*, in *Arithmetic Geometry*, §4.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

section Curve

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]

local notation "f" => (X ↘ Spec (CommRingCat.of k))

omit [IsProper (X ↘ Spec (.of k))] in
/-- A smooth geometrically connected curve over a separably closed field has a rational point. -/
private theorem exists_section [IsSepClosed k] : ∃ x₀ : Spec (.of k) ⟶ X, x₀ ≫ f = 𝟙 _ := by
  have := SmoothOfRelativeDimension.smooth 1 f
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton f
  obtain ⟨x₀, hx₀⟩ := (Scheme.Hom.denseRange_rationalSections f).nonempty
  exact ⟨x₀, hx₀⟩

/-- A smooth proper geometrically connected curve over a separably closed field has nonspecial
translates: every line bundle on its base change to a field becomes rank-one nonspecial after a
twist by a line bundle on the curve. -/
theorem hasNonspecialTranslates_of_isSepClosed [IsSepClosed k] : HasNonspecialTranslates f := by
  refine (hasNonspecialTranslates_iff f).mpr fun K _ s a ↦ ?_
  obtain ⟨φ, rfl⟩ := Spec.map_surjective s
  let _ : Algebra k K := φ.hom.toAlgebra
  let _ : (pullback (Spec.map φ) f).Over (Spec (.of K)) := ⟨pullback.fst _ _⟩
  obtain ⟨M, N, h₀, h₁, hN⟩ := exists_nonspecial_groundField_translate K (QuotientGroup.mk a)
  have : IsProper (pullback (Spec.map φ) f ↘ Spec (.of K)) :=
    inferInstanceAs (IsProper (pullback.fst _ _))
  have : CompactSpace ↥(pullback (Spec.map φ) f) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst (Spec.map φ) f)
  have : QuasiSeparatedSpace ↥(pullback (Spec.map φ) f) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.fst (Spec.map φ) f)
  refine ⟨.mk M, (congrArg _ hN.symm).trans ?_⟩
  exact (relativePicardRankOneNonspecialLocus_mk f (T := Over.mk (Spec.map φ)) N).trans
    (N.rankOneNonspecialLocus_eq_univ_of_field h₀ h₁)

/-- The comparison of the relative Picard presheaf of a smooth proper geometrically connected curve
over a separably closed field with its fppf sheafification is an isomorphism, because the curve has
a rational point. -/
theorem isIso_relativePicardToFppfSheaf_of_isSepClosed [IsSepClosed k] :
    IsIso (relativePicardToFppfSheaf f) :=
  have ⟨_, hx₀⟩ := exists_section k X
  isIso_relativePicardToFppfSheaf_of_section hx₀

/-- **A smooth proper geometrically connected curve over a separably closed field has a Picard
scheme.** The relative Picard fppf sheaf is representable, in every genus. -/
instance hasPicardScheme_of_isSepClosed [IsSepClosed k] : HasPicardScheme f :=
  have ⟨_, hx₀⟩ := exists_section k X
  hasPicardScheme_of_hasNonspecialTranslates
    (relativeEffectiveCartierDegreeSubfunctor f (X.genus k)).toFunctor.representableBy
    (Scheme.hasGenus_genus k X) hx₀ (hasNonspecialTranslates_of_isSepClosed k X)

/-- The Picard scheme of a smooth proper geometrically connected curve over a separably closed
field is smooth, of relative dimension the genus. -/
theorem smoothOfRelativeDimension_picardScheme_of_isSepClosed [IsSepClosed k] :
    SmoothOfRelativeDimension (X.genus k) (picardScheme f).hom :=
  have ⟨_, hx₀⟩ := exists_section k X
  smoothOfRelativeDimension_picardScheme_of_hasNonspecialTranslates (Scheme.hasGenus_genus k X) hx₀
    (hasNonspecialTranslates_of_isSepClosed k X) fun _ _ ↦ inferInstance

/-- Every degree component of the Picard scheme of a smooth proper geometrically connected curve
over a separably closed field, and in particular its Jacobian, is smooth of relative dimension the
genus. -/
theorem smoothOfRelativeDimension_picardComponent_of_isSepClosed [IsSepClosed k] (d : ℤ) :
    SmoothOfRelativeDimension (X.genus k) (picardComponent f d).hom := by
  have h := smoothOfRelativeDimension_picardScheme_of_isSepClosed k X
  let e := picardSchemeDegreeLocusIso f (isLocallyConstant_picardSchemeDegree f) d
  rw [← Over.w e.inv]
  exact (MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension _) e.inv.left
    _).2 (IsZariskiLocalAtSource.comp h _)

end Curve

end

end TauCeti.AlgebraicGeometry
