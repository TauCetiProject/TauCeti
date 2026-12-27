/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Normalization
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Affine
public import TauCeti.RingTheory.UniversallyJapanese
import TauCeti.AlgebraicGeometry.Normalization.Basic
import TauCeti.AlgebraicGeometry.Normalization.Modification

/-!
# Affineness and normalization in dimension at most one

An integral scheme of dimension at most one, separated and locally of finite type over an
Artinian universally Japanese ring (in particular over a field), is affine if and only if its
normalization in its function field is affine
(`AlgebraicGeometry.Scheme.isAffine_iff_isAffine_normalization`). This reduces affineness
questions for curves to the normal case.

The normalization morphism is finite by
`isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType`
and is a modification by
`TauCeti.AlgebraicGeometry.isModification_fromNormalization_fromSpecStalk_genericPoint`.
The equivalence therefore follows from
`AlgebraicGeometry.Scheme.Hom.isAffine_iff_of_isModification`.

## References

* [Stacks Project, Lemma 32.11.1](https://stacks.math.columbia.edu/tag/01ZT) (the target of a
  finite surjective morphism from an affine scheme is affine).
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) [IsIntegral X] (R : Type u) [CommRing R] [IsArtinianRing R]
  [TauCeti.Ring.IsUniversallyJapanese R] [X.Over (Spec (.of R))]

/-- An integral scheme of Krull dimension at most one which is separated and locally of finite type
over an Artinian universally Japanese ring `R` (for instance a field) is affine exactly when its
normalization is affine. -/
theorem isAffine_iff_isAffine_normalization [IsSeparated (X ↘ Spec (.of R))]
    [LocallyOfFiniteType (X ↘ Spec (.of R))]
    (hX : topologicalKrullDim X ≤ 1) :
    IsAffine X ↔ IsAffine (X.fromSpecStalk (genericPoint X)).normalization := by
  have : IsSchemeTheoreticallyDominant (X.fromSpecStalk (genericPoint X)) := .of_isDominant _
  have : IsFinite (X.fromSpecStalk (genericPoint X)).fromNormalization :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType (X ↘ Spec (.of R))
  exact (X.fromSpecStalk (genericPoint X)).fromNormalization.isAffine_iff_of_isModification R hX

end AlgebraicGeometry.Scheme
