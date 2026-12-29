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
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RationalPoint
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Nonspecial.DisjointSections
import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidified.Sheaf

/-!
# The Picard scheme of a smooth proper curve over a separably closed field

A smooth proper geometrically connected curve `X` over a separably closed field `k` has a Picard
scheme (`hasPicardScheme_of_isSepClosed`): the relative Picard fppf sheaf of `X` over `k` is
representable. The genus of `X` is arbitrary.

A smooth curve over a separably closed field has infinitely many rational points. Over the
one-point base `Spec k`, any `2 g + 1` of them are pairwise disjoint sections, so the theorems of
`TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Nonspecial.DisjointSections` apply: every line bundle
on the base change of `X` to a field becomes rank-one nonspecial after a twist by a line bundle on
`X` (`hasNonspecialTranslates_of_isSepClosed`), and the Picard scheme is glued from translates of
the chart of rank-one nonspecial divisors of degree the genus.
A rational point also makes the relative Picard presheaf an fppf sheaf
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

/-- A smooth proper geometrically connected curve of genus `g` over a separably closed field has
`2 g + 1` pairwise disjoint sections over `Spec k`, in the form taken by
`HasNonspecialTranslates.of_sections` and `hasPicardScheme_of_sections`. -/
private theorem exists_sections [IsSepClosed k] :
    ∃ σ : Fin (2 * X.genus k + 1) → (Spec (.of k) ⟶ X), (∀ i, σ i ≫ f = 𝟙 _) ∧
      ∀ s, Function.Injective fun i ↦ σ i s := by
  have := SmoothOfRelativeDimension.smooth 1 f
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton f
  have hdim := topologicalKrullDim_eq_of_smoothOfRelativeDimension f (n := 1)
  obtain ⟨σ, hσ, hinj⟩ := Scheme.Hom.exists_injective_rationalSections f (hdim ▸ by norm_num) _
  exact ⟨σ, hσ, fun s ↦ by rwa [Subsingleton.elim s default]⟩

/-- A smooth proper geometrically connected curve over a separably closed field has nonspecial
translates: every line bundle on its base change to a field becomes rank-one nonspecial after a
twist by a line bundle on the curve. -/
theorem hasNonspecialTranslates_of_isSepClosed [IsSepClosed k] : HasNonspecialTranslates f :=
  have ⟨_, hσ, hdisj⟩ := exists_sections k X
  .of_sections (Scheme.hasGenus_genus k X) hσ hdisj (by simp)

/-- The comparison of the relative Picard presheaf of a smooth proper geometrically connected curve
over a separably closed field with its fppf sheafification is an isomorphism, because the curve has
a rational point. -/
theorem isIso_relativePicardToFppfSheaf_of_isSepClosed [IsSepClosed k] :
    IsIso (relativePicardToFppfSheaf f) :=
  have ⟨_, hσ, _⟩ := exists_sections k X
  have := SmoothOfRelativeDimension.smooth 1 f
  isIso_relativePicardToFppfSheaf_of_section (hσ 0)

/-- **A smooth proper geometrically connected curve over a separably closed field has a Picard
scheme.** The relative Picard fppf sheaf is representable, in every genus. -/
instance hasPicardScheme_of_isSepClosed [IsSepClosed k] : HasPicardScheme f :=
  have ⟨_, hσ, hdisj⟩ := exists_sections k X
  hasPicardScheme_of_sections (Scheme.hasGenus_genus k X) hσ hdisj (by simp)

/-- The Picard scheme of a smooth proper geometrically connected curve over a separably closed
field is smooth, of relative dimension the genus. -/
theorem smoothOfRelativeDimension_picardScheme_of_isSepClosed [IsSepClosed k] :
    SmoothOfRelativeDimension (X.genus k) (picardScheme f).hom :=
  have ⟨_, hσ, hdisj⟩ := exists_sections k X
  smoothOfRelativeDimension_picardScheme_of_sections (Scheme.hasGenus_genus k X) hσ hdisj
    (by simp)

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
