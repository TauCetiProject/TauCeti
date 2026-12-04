/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Localization
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Contraction
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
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
The localized morphism inherits the contraction property from `IsContraction.pullback_snd`.

## References

* [The Stacks Project, Lemma 54.16.4](https://stacks.math.columbia.edu/tag/0C2L).
* Adapted from `QPainleve/AlgebraicGeometry/IntersectionNumber/ExceptionalCurve/Localization.lean`
  in [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0).
-/

public section

open CategoryTheory Limits TopologicalSpace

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
  have : IsIso (subschemeMap (E.comap a) E a (E.le_map_comap a)) :=
    E.isIso_subschemeMap_comap_fromSpecStalk f hp
  have : Flat a := inferInstanceAs (Flat (pullback.fst f (Y.fromSpecStalk p)))
  exact hE.comap_of_isIso_subschemeMap a (hE.isEffectiveCartier.comap a)

end IdealSheafData.IsExceptionalCurveOfFirstKind

namespace Hom

open IdealSheafData

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {p : Y}

local notation "s" => Y.fromSpecStalk p
local notation "g" => pullback.snd f s
local notation "J" => Hom.ker (Y.fromSpecResidueField p)
local notation "K" => Hom.ker (Spec.map (Y.residue p))

/-- If `f` is an isomorphism away from a closed point, its localization at that point is
an isomorphism off the closed point of the local spectrum. -/
theorem support_ker_residue_compl_le_isoLocus_pullback_snd_fromSpecStalk
    (hp : IsClosed ({p} : Set Y)) (hU : (J).support.compl ≤ f.isoLocus) :
    (K).support.compl ≤ (g).isoLocus := by
  rw [← Y.ker_fromSpecResidueField_comap_fromSpecStalk hp, support_comap]
  exact ((Y.fromSpecStalk p).preimage_mono hU).trans
    (f.preimage_isoLocus_le_of_isPullback (IsPullback.of_hasPullback f s).flip)

end Hom

end AlgebraicGeometry.Scheme
