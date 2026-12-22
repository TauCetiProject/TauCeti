/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Localization
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Basic
public import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum

/-!
# Localizing a contraction at an exceptional fibre

Let `f : X ⟶ Y` map an exceptional curve of the first kind to `p`. Its inverse image under
base change to `Spec 𝒪_{Y,p}` is again exceptional of the first kind. The projection identifies
each thickening with the original thickening by
`IdealSheafData.isIso_subschemeMap_comap_fromSpecStalk`. If the curve is the
scheme-theoretic fibre over the closed point `p`, the inverse image is the closed fibre of
the localized morphism (`Scheme.Hom.comap_ker_residue_pullback_snd_fromSpecStalk`). If `f` is an
isomorphism off `p`, the localized morphism is an isomorphism off the closed point of the local
spectrum. This is the reduction to the local-ring problem in Castelnuovo's contraction theorem.

## References

* [The Stacks Project, Lemma 54.16.4](https://stacks.math.columbia.edu/tag/0C2L).
* Adapted from `QPainleve/AlgebraicGeometry/IntersectionNumber/ExceptionalCurve/Localization.lean`
  in [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0).
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme

namespace IdealSheafData.IsExceptionalCurveOfFirstKind

/-- An exceptional curve of the first kind pulls back to one after localizing the base
at a point if its support maps into the generizations of that point. -/
theorem comap_pullback_fst_fromSpecStalk {X Y : Scheme.{u}} {E : X.IdealSheafData}
    (hE : E.IsExceptionalCurveOfFirstKind) (f : X ⟶ Y) {p : Y}
    (hp : ∀ x ∈ (E.support : Set X), f x ⤳ p) :
    (E.comap (pullback.fst f (Y.fromSpecStalk p))).IsExceptionalCurveOfFirstKind := by
  let a := pullback.fst f (Y.fromSpecStalk p)
  have := E.isIso_subschemeMap_comap_fromSpecStalk f hp
  have : Flat a := inferInstanceAs (Flat (pullback.fst f (Y.fromSpecStalk p)))
  exact hE.comap_of_isIso_subschemeMap a (hE.isEffectiveCartier.comap a)

end IdealSheafData.IsExceptionalCurveOfFirstKind

end AlgebraicGeometry.Scheme
