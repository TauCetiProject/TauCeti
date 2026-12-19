/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Charted
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# Points of a separated scheme form a separated functor

Let `k` be an algebra over a commutative ring `R` and `Y` a scheme over `Spec R`. The points of `Y`
with values in `k`-algebras (`TauCeti.CommAlgCat.algPointsFunctor R k`) form a separated functor
(`CategoryTheory.Functor.IsSeparated`) as soon as `Y` is separated over `Spec R`: two points
`x, y : Spec A ⟶ Y` over `Spec R` agree after a map `φ : A ⟶ B` of `k`-algebras exactly when `φ`
kills an ideal of `A`, the ideal cutting out the preimage of the closed diagonal of `Y`.

## Main results

* `TauCeti.CommAlgCat.isSeparated_algPointsFunctor_obj`: the points of a scheme separated over
  `Spec R`, with values in `k`-algebras, form a separated functor.

## References

* `grh-lean`, https://github.com/lsernau/grh-lean (revision `72fead1`), file
  `src/Lib/General/Geometry/PointsOfProperSchemes.lean` (declaration
  `New.Variety.isSeparatedFunctor_algPointsOf`); Apache 2.0, Copyright 2026 Anthropic, PBC.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace TauCeti.CommAlgCat

variable {R k : Type u} [CommRing R] [CommRing k] [Algebra R k]

/-- **Points of a separated scheme form a separated functor.** If `Y` is separated over `Spec R`,
its points with values in `k`-algebras form a separated functor: two points agree after a map
`φ` of `k`-algebras exactly when `φ` kills a certain ideal. -/
theorem isSeparated_algPointsFunctor_obj (Y : Over (Spec (CommRingCat.of R))) [IsSeparated Y.hom] :
    (opOp (_root_.CommAlgCat.{u} k) ⋙ (algPointsFunctor R k).obj Y).IsSeparated
      (forget₂ (_root_.CommAlgCat.{u} k) CommRingCat) := by
  refine Functor.isSeparated_iff.2 fun A x y ↦ ?_
  obtain ⟨I, hI⟩ := Scheme.Hom.exists_ideal_le_ker_iff_points_eq_of_isSeparated Y.hom x.left y.left
    (by rw [Over.w x, Over.w y])
  refine ⟨I, fun B φ ↦ Iff.trans ?_ (hI _ ((forget₂ _ CommRingCat).map φ))⟩
  -- A point over `Spec R` is determined by its underlying morphism of schemes.
  exact ⟨fun h ↦ congrArg CommaMorphism.left h, fun h ↦ Over.OverMorphism.ext h⟩

end TauCeti.CommAlgCat
