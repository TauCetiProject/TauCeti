/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.Curves.Degree.Pullback.Basic
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.Normalization.Finite
import TauCeti.AlgebraicGeometry.Normalization.Modification

/-!
# The degree of a line bundle on the normalization of a curve

Let `X` be an integral proper curve over a field `k`, possibly singular, and let
`ν : X' ⟶ X` be its normalization in its function field. Then pulling back along `ν` preserves the
Euler-characteristic degree of every line-bundle class:

`deg_k (ν^* L) = deg_k L`

(`TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_fromNormalization`). Thus degrees
on a singular integral curve can be computed on its regular model `X'`.

The normalization is finite over `X` because fields are universally Japanese
(`isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType`), hence a
modification (`isModification_fromNormalization_fromSpecStalk_genericPoint`), and degrees are
invariant under finite modifications
(`TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_of_isModification`).

This adapts `eulerDegree_pullback_normalization` of QPainleve
(<https://github.com/q-painleve-lean/QPainleve>, Apache 2.0), which computes the same degree
through the cokernel of `𝒪_X ⟶ ν_* 𝒪_{X'}`.

## References

* [The Stacks Project, Section 33.44](https://stacks.math.columbia.edu/tag/0AYQ): degrees on
  proper curves.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 7.3 (the degree of the pullback of
  a divisor along a finite morphism of curves).
-/

public section

open AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
  [((X.fromSpecStalk (genericPoint X)).normalization).Over (Spec (.of k))]
  [((X.fromSpecStalk (genericPoint X)).fromNormalization).IsOver (Spec (.of k))]

/-- **The degree on the normalization.** For an integral proper curve `X` over a field `k`, possibly
singular, the pullback of a line-bundle class to the normalization of `X` in its function field has
the same Euler-characteristic degree over `k`. -/
@[simp]
theorem eulerDegree_pullback_fromNormalization (a : LineBundleClass X) :
    eulerDegree k (pullback (X.fromSpecStalk (genericPoint X)).fromNormalization a) =
      eulerDegree k a := by
  have := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (X ↘ Spec (.of k))
  have : RelativeDimensionLE 1 (X ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_subsingleton _).mpr
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k).le
  exact eulerDegree_pullback_of_isModification k _ a

end TauCeti.AlgebraicGeometry.LineBundleClass
