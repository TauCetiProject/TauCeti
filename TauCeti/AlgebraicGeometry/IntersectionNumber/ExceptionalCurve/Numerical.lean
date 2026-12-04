/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Basic
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Restriction
import TauCeti.AlgebraicGeometry.Curves.Genus.Zero

/-!
# Numerical recognition of exceptional curves

An exceptional curve of the first kind `E` is, by definition, an effective Cartier divisor
isomorphic to a projective line `ℙ¹_κ` on which the normal bundle `𝒪_X(E)|_E` is `𝒪(-1)`
(`AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind`). Over an algebraically
closed field `k` this can be read off from two numbers: an effective Cartier divisor `E` that is a
curve over `k` is exceptional of the first kind exactly when it has arithmetic genus zero,
`dim_k H¹(E, 𝒪_E) = 0`, and self-intersection `E · E = -1`. Over any base field `k`, an exceptional
curve has `H¹(E, 𝒪_E) = 0` and `E · E = -dim_k H⁰(E, 𝒪_E)`. The converse over an algebraically
closed field uses that a curve of genus zero is the projective line over `k`
(`AlgebraicGeometry.Scheme.finrank_cohomology_one_trivial_eq_zero_iff_exists_iso_projectiveLine`).
This is the form in which Castelnuovo's contractibility criterion is usually stated.

The self-intersection is the degree `deg_k 𝒪_X(E)|_E` of the normal bundle. On a projective
scheme over `k` it is also the square of the class of `𝒪_X(E)` under the surface intersection
pairing `TauCeti.AlgebraicGeometry.Chow.classIntersectionNumber`.

## Main results

In the namespace `AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier`:

* `isExceptionalCurveOfFirstKind_iff_finrank_cohomology_one_and_intersectionNumber`: over an
  algebraically closed field, an effective Cartier divisor that is a curve is exceptional of the
  first kind if and only if it has genus zero and normal bundle of degree `-1`.
* `isExceptionalCurveOfFirstKind_iff_finrank_cohomology_one_and_classIntersectionNumber`: the
  same, with the self-intersection computed by the surface intersection pairing of a projective
  scheme.

In the namespace `AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind`:

* `exists_iso_projectiveLine`: an exceptional curve proper over an algebraically closed field `k`
  is the projective line over `k` itself.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem V.5.7 (Castelnuovo) and
  Example IV.1.3.5.
* Adapted from [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
  `QPainleve/AlgebraicGeometry/IntersectionNumber/ExceptionalCurve/Numerical.lean`.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open Module (finrank)

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} {I : X.IdealSheafData}

namespace IsEffectiveCartier

/-- **Numerical recognition of exceptional curves.** Over an algebraically closed field `k`, an
effective Cartier divisor `E` on `X` that is a curve over `k` is an exceptional curve of the first
kind if and only if it has genus zero, `dim_k H¹(E, 𝒪_E) = 0`, and self-intersection `-1`: the
normal bundle `𝒪_X(E)|_E` has degree `-1` over `k`. -/
theorem isExceptionalCurveOfFirstKind_iff_finrank_cohomology_one_and_intersectionNumber
    [I.subscheme.Over (Spec (.of k))] [I.subscheme.IsCurveOver k] (hI : I.IsEffectiveCartier) :
    I.IsExceptionalCurveOfFirstKind ↔
      finrank k (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 1) = 0 ∧
        LineBundleClass.intersectionNumber k I.subschemeι
          (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ = -1 := by
  refine ⟨fun hE ↦ ⟨hE.finrank_cohomology_one_trivial_eq_zero k, ?_⟩, fun ⟨hg, hdeg⟩ ↦ ?_⟩
  · -- The global functions on `E ≅ ℙ¹_k` are the constants `k`.
    obtain ⟨e, _⟩ :=
      finrank_cohomology_one_trivial_eq_zero_iff_exists_iso_projectiveLine.mp
        (hE.finrank_cohomology_one_trivial_eq_zero k)
    rw [hE.intersectionNumber_self k, e.hom.finrank_cohomology_trivial_of_isIso k 0,
      projectiveLine.finrank_cohomology_zero_trivial, Nat.cast_one]
  · -- A curve of genus zero over `k` is `ℙ¹_k`, and the degree over `k` is the degree on `ℙ¹_k`.
    obtain ⟨e, he⟩ := finrank_cohomology_one_trivial_eq_zero_iff_exists_iso_projectiveLine.mp hg
    have : e.inv.IsOver (Spec (.of k)) :=
      ⟨by rw [← comp_over e.hom (Spec (.of k)), e.inv_hom_id_assoc]⟩
    refine isExceptionalCurveOfFirstKind_iff_intersectionNumber.mpr ⟨hI, k, inferInstance,
      e.symm, ?_⟩
    rw [LineBundleClass.intersectionNumber_def, Iso.symm_hom, ← LineBundleClass.pullback_comp,
      LineBundleClass.eulerDegree_pullback_of_isIso e.inv (comp_over e.inv _),
      ← LineBundleClass.intersectionNumber_def, hdeg]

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

end IsEffectiveCartier

namespace IsExceptionalCurveOfFirstKind

/-- **An exceptional curve over an algebraically closed field is the projective line over that
field.** If an exceptional curve of the first kind `E` is proper over an algebraically closed field
`k`, then `E` is isomorphic to `ℙ¹_k` over `k`: the field `κ` with `E ≅ ℙ¹_κ` can be taken to be
`k`. -/
theorem exists_iso_projectiveLine [I.subscheme.Over (Spec (.of k))]
    [IsProper (I.subscheme ↘ Spec (.of k))] (hE : I.IsExceptionalCurveOfFirstKind) :
    ∃ e : I.subscheme ≅ projectiveLine k, e.hom.IsOver (Spec (.of k)) := by
  have := hE.isIntegral_subscheme
  have : I.subscheme.IsCurveOver k := isCurveOver_iff.mpr
    ⟨inferInstance, inferInstance, hE.topologicalKrullDim_subscheme⟩
  exact finrank_cohomology_one_trivial_eq_zero_iff_exists_iso_projectiveLine.mp
    (hE.finrank_cohomology_one_trivial_eq_zero k)

end IsExceptionalCurveOfFirstKind

end AlgebraicGeometry.Scheme.IdealSheafData
