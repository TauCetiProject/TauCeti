/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Numerical.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Restriction

/-!
# Numerical recognition of exceptional curves on a projective scheme

On a projective scheme `X` over an algebraically closed field `k`, the self-intersection of an
effective Cartier divisor `E` that is a curve over `k` is the square of the class of `𝒪_X(E)`
under the surface intersection pairing `TauCeti.AlgebraicGeometry.Chow.classIntersectionNumber`.
So `E` is an exceptional curve of the first kind exactly when it has arithmetic genus zero and
this square is `-1`. This is the form in which Castelnuovo's contractibility criterion is usually
stated.

## Main results

In the namespace `AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier`:

* `isExceptionalCurveOfFirstKind_iff_finrank_cohomology_one_and_classIntersectionNumber`: the
  numerical recognition of exceptional curves with the self-intersection computed by the
  surface intersection pairing.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem V.5.7 (Castelnuovo).
* Adapted from [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
  `QPainleve/AlgebraicGeometry/IntersectionNumber/ExceptionalCurve/Numerical.lean`.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open Module (finrank)

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} {I : X.IdealSheafData}

/-- **Numerical recognition of exceptional curves on a projective scheme.** Over an algebraically
closed field `k`, an effective Cartier divisor `E` on a projective `k`-scheme `X` that is a curve
over `k` is an exceptional curve of the first kind if and only if it has genus zero,
`dim_k H¹(E, 𝒪_E) = 0`, and the class of `𝒪_X(E)` has square `-1` under the surface intersection
pairing. -/
theorem isExceptionalCurveOfFirstKind_iff_finrank_cohomology_one_and_classIntersectionNumber
    [X.Over (Spec (.of k))] [X.IsProjectiveOver k] [I.subscheme.IsCurveOver k]
    (hI : I.IsEffectiveCartier) :
    I.IsExceptionalCurveOfFirstKind ↔
      finrank k (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 1) = 0 ∧
        Chow.classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
          (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ = -1 := by
  have : IsIntegral I.subscheme := IsCurveOver.toIsIntegral (k := k)
  rw [Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf k I hI
    (IsCurveOver.topologicalKrullDim_eq_one k).le]
  exact hI.isExceptionalCurveOfFirstKind_iff_finrank_cohomology_one_and_intersectionNumber

end AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier
