/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Descent.Projective.Basic

/-!
# Projectivity descends along finite extensions of fields

A projective embedding after a finite field extension gives an affine cover by the
nonvanishing loci of sections of a line bundle over the original field. The cover comes from
norms of homogeneous coordinate ratios. Properness descends along the base change.

## References

* The Stacks Project, Tag 0BD4, for descent of ampleness along finite locally free surjections.
-/

public section

open CategoryTheory Limits
open scoped AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u

/-- A scheme over a field is projective if a finite extension makes it projective. -/
theorem isProjectiveOver_of_finiteFieldExtension
    {k K : Type u} [Field k] [Field K] [Algebra k K] [Module.Finite k K]
    {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of K))]
    [Y.IsProjectiveOver K] {π : Y ⟶ X}
    (h : IsPullback π (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :
    X.IsProjectiveOver k := by
  let : Algebra.FinitePresentation k K := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact isProjectiveOver_of_isPullback_of_finite_faithfullyFlat h

end AlgebraicGeometry.Scheme
