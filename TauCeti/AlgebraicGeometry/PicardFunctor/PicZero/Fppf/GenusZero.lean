/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.GenusZero.Basic


/-!
# The degree-zero Picard sheaf in genus zero

After a finite field extension a smooth proper geometrically connected curve of genus
zero becomes the projective line. Separation for the splitting cover descends uniqueness
in each degree to the original field. Restriction of a ground-field section supplies
existence in every degree, with the zero section in degree zero. The ground-field spectrum
therefore represents each degree component and in particular the degree-zero Picard fppf sheaf.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

open TauCeti.AlgebraicGeometry

universe u

/-- The degree-zero Picard sheaf of a smooth proper geometrically connected curve of genus zero
is represented by the ground-field spectrum, including curves without a rational point. -/
def relativePicardDegreeZeroFppfSheafRepresentableByOfGenusEqZero
    {k : Type u} [Field k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))]
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0) :
    ((relativePicardDegreeZeroFppfSheaf (X ↘ Spec (.of k))).obj ⋙
      CategoryTheory.forget AddCommGrpCat).RepresentableBy (Over.mk (𝟙 (Spec (.of k)))) :=
  (X.relativePicardDegreeFppfSubfunctorRepresentableByOfGenusEqZero hg 0).ofIso
    (relativePicardDegreeZeroFppfSheafIso (X ↘ Spec (.of k))).symm

/-- Every map to the representing ground-field spectrum classifies the zero section. -/
@[simp↓]
theorem relativePicardDegreeZeroFppfSheafRepresentableByOfGenusEqZero_homEquiv
    {k : Type u} [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))]
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    {T : Over (Spec (.of k))} (g : T ⟶ Over.mk (𝟙 (Spec (.of k)))) :
    (X.relativePicardDegreeZeroFppfSheafRepresentableByOfGenusEqZero hg).homEquiv g = 0 := by
  let e := (relativePicardDegreeZeroFppfSheafIso (X ↘ Spec (.of k))).app (op T)
  have h := X.subsingleton_relativePicardDegreeFppfSubfunctor_obj_of_genus_eq_zero hg 0 T
  apply e.toEquiv.injective
  exact h.elim _ _

end AlgebraicGeometry.Scheme
