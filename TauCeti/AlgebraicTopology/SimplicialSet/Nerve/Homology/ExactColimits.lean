/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Homology.DerivedColimit

/-!
# Category homology vanishes when colimits are exact

Let `C` be a category and `A` an abelian category with exact coproducts such that `C ⥤ A` admits
projective resolutions, for example if `A` has enough projectives. If the colimit functor
`(C ⥤ A) ⥤ A` is exact, the homology `Hₙ(C, M)` of `C` with coefficients in each functor
`M : C ⥤ A` vanishes for `n > 0`. So the chain complex of `C` with coefficients in `M`
resolves the colimit of `M`. The main example is a filtered category `C`, for a category `A` that
satisfies Grothendieck's axiom AB5.

The case of a category with a terminal object is in
`TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Homology.Terminal`.

Fargues and Scholze present the functions on the space of Langlands parameters as a derived colimit
over the category of finitely generated free groups over a discrete group. If this category is
filtered, the vanishing here shows that the derived colimit is the ordinary colimit.

## Main declarations

* `TauCeti.isZero_categoryHomology_succ_of_hasExactColimitsOfShape`: the vanishing for exact
  colimits.
* `TauCeti.isZero_categoryHomology_succ_of_isFiltered`: the vanishing for filtered categories.
* `TauCeti.quasiIso_categoryChainComplexToSingle₀_of_hasExactColimitsOfShape`: the chain complex
  resolves the colimit.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VIII.3.5.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38 (1994), Section 2.6.
-/

public section

open CategoryTheory Limits

universe u v u' v'

namespace TauCeti

variable {C : Type u} [Category.{v} C] {A : Type u'} [Category.{v'} A] [Abelian A]
  [HasCoproducts.{max u v} A] [AB4OfSize.{max u v} A] [HasProjectiveResolutions (C ⥤ A)]
  [HasColimitsOfShape C A]

/-- **If colimits of shape `C` are exact, the homology of `C` vanishes in positive degrees.** -/
theorem isZero_categoryHomology_succ_of_hasExactColimitsOfShape [HasExactColimitsOfShape C A]
    (M : C ⥤ A) (n : ℕ) : IsZero (categoryHomology M (n + 1)) := by
  obtain ⟨P⟩ := (HasProjectiveResolutions.out M).out
  refine IsZero.of_iso ?_ (P.categoryHomologyIso (n + 1))
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ (n + 2) _ n (by simp) (by simp)]
  exact (P.exact_succ n).map colim

/-- If colimits of shape `C` are exact, the chain complex of `C` with coefficients in `M` is a
resolution of the colimit of `M`. -/
theorem quasiIso_categoryChainComplexToSingle₀_of_hasExactColimitsOfShape
    [HasExactColimitsOfShape C A] (M : C ⥤ A) : QuasiIso (categoryChainComplexToSingle₀ M) :=
  (quasiIso_categoryChainComplexToSingle₀_iff M).mpr
    (isZero_categoryHomology_succ_of_hasExactColimitsOfShape M)

omit [HasColimitsOfShape C A] in
/-- **The homology of a filtered category vanishes in positive degrees**, with coefficients in a
category in which filtered colimits are exact. -/
theorem isZero_categoryHomology_succ_of_isFiltered [IsFiltered C]
    [HasFilteredColimitsOfSize.{v, u} A] [AB5OfSize.{v, u} A] (M : C ⥤ A) (n : ℕ) :
    IsZero (categoryHomology M (n + 1)) :=
  isZero_categoryHomology_succ_of_hasExactColimitsOfShape M n

end TauCeti
