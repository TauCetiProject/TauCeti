/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier
public import TauCeti.AlgebraicGeometry.Blowup.Ramification
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Ramification

import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus

/-!
# The canonical bundle of a blowup

When a locally Noetherian scheme and the blowup of a locally regular centre of codimension `c`
are smooth of the same relative dimension over the base ring, the canonical bundle of the blowup
is the pullback of the original canonical bundle twisted by `(c - 1) E`, where `E` is the
exceptional divisor. The twist follows from the ramification ideal formula.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Exercise II.8.5.
* [P. Hacking, *583C Lecture notes*, Proposition 7.2][Hacking].

[Hacking]: https://paulhacking.github.io/surfaces.pdf#page=35
-/

public section

open CategoryTheory Limits
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}} (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
  (I : X.IdealSheafData) [I.blowup.Over (Spec (.of R))] [I.blowupToBase.IsOver (Spec (.of R))]

variable (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of R))]
  [SmoothOfRelativeDimension n (I.blowup ↘ Spec (.of R))] [IsLocallyNoetherian X]

private theorem imageIdealSheaf_twistedToUnit_canonicalBundleMap_blowup {c : ℕ}
    (hI : I.IsLocallyRegular c) :
    haveI := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
    haveI := SmoothOfRelativeDimension.smooth n (I.blowup ↘ Spec (.of R))
    (InvertibleSheaf.twistedToUnit
      ((InvertibleSheaf.pullback I.blowupToBase).obj (X.canonicalBundle R n))
      (I.blowup.canonicalBundle R n) (I.blowupToBase.canonicalBundleMap R n).hom).imageIdealSheaf =
      (I.comap I.blowupToBase) ^ (c - 1) := by
  have := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
  have := SmoothOfRelativeDimension.smooth n (I.blowup ↘ Spec (.of R))
  exact (ramificationIdealSheaf_eq_imageIdealSheaf_twistedToUnit_canonicalBundleMap
    R I.blowupToBase n).symm.trans (I.ramificationIdealSheaf_blowupToBase_of_isLocallyRegular R hI)

/-- The isomorphism identifying the twist of the pullback on top forms with the exceptional ideal
power is the factorization of that map through its image. -/
noncomputable def pullbackCanonicalBundleTensorCanonicalBundleDualIsoExceptionalIdealPow
    {c : ℕ} (hI : I.IsLocallyRegular c) :
    haveI := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
    haveI := SmoothOfRelativeDimension.smooth n (I.blowup ↘ Spec (.of R))
    haveI hPow := TauCeti.isEffectiveCartier_pow I.isEffectiveCartier_comap_blowupToBase (c - 1)
    (InvertibleSheaf.tensorProduct
      ((InvertibleSheaf.pullback I.blowupToBase).obj (X.canonicalBundle R n))
      (InvertibleSheaf.dual (I.blowup.canonicalBundle R n))).obj ≅ hPow.toInvertibleSheaf.obj := by
  have := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
  have := SmoothOfRelativeDimension.smooth n (I.blowup ↘ Spec (.of R))
  exact InvertibleSheaf.tensorProductDualIsoOfImageIdealSheaf _ _
    (I.imageIdealSheaf_twistedToUnit_canonicalBundleMap_blowup R n hI)

/-- The pullback on top forms, after tensoring by the dual of the blowup's canonical bundle,
is the inclusion of the exceptional ideal power into the structure sheaf. This inclusion
corresponds by duality to the canonical section of the exceptional twist. -/
@[simp]
theorem pullbackCanonicalBundleTensorCanonicalBundleDualIsoExceptionalIdealPow_hom_sheafιUnit
    {c : ℕ} (hI : I.IsLocallyRegular c) :
    haveI := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
    haveI := SmoothOfRelativeDimension.smooth n (I.blowup ↘ Spec (.of R))
    haveI hPow := TauCeti.isEffectiveCartier_pow I.isEffectiveCartier_comap_blowupToBase (c - 1)
    (I.pullbackCanonicalBundleTensorCanonicalBundleDualIsoExceptionalIdealPow R n hI).hom ≫
        eqToHom hPow.toInvertibleSheaf_obj ≫ ((I.comap I.blowupToBase) ^ (c - 1)).sheafιUnit =
      InvertibleSheaf.twistedToUnit
        ((InvertibleSheaf.pullback I.blowupToBase).obj (X.canonicalBundle R n))
        (I.blowup.canonicalBundle R n) (I.blowupToBase.canonicalBundleMap R n).hom := by
  have := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
  have := SmoothOfRelativeDimension.smooth n (I.blowup ↘ Spec (.of R))
  exact InvertibleSheaf.tensorProductDualIsoOfImageIdealSheaf_hom_sheafιUnit _ _ _

/-- **The canonical bundle formula for a regular-center blowup.** When `X` and `Bl_I X` are smooth
of relative dimension `n` over `Spec R`, `X` is locally Noetherian, and `I` is locally regular of
codimension `c`, the canonical bundle `ω_{Bl_I X/R}` is isomorphic to
`π^* ω_{X/R} ⊗ 𝒪((c - 1) E)`. The comparison is obtained by untwisting
`pullbackCanonicalBundleTensorCanonicalBundleDualIsoExceptionalIdealPow`. -/
noncomputable def canonicalBundleIsoPullbackTensorDualExceptionalIdealPow {c : ℕ}
    (hI : I.IsLocallyRegular c) :
    haveI := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
    haveI := SmoothOfRelativeDimension.smooth n (I.blowup ↘ Spec (.of R))
    haveI hPow : ((I.comap I.blowupToBase) ^ (c - 1)).IsEffectiveCartier :=
      TauCeti.isEffectiveCartier_pow I.isEffectiveCartier_comap_blowupToBase (c - 1)
    (I.blowup.canonicalBundle R n).obj ≅
      (InvertibleSheaf.tensorProduct
        ((InvertibleSheaf.pullback I.blowupToBase).obj (X.canonicalBundle R n))
        (InvertibleSheaf.dual hPow.toInvertibleSheaf)).obj := by
  have := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
  have := SmoothOfRelativeDimension.smooth n (I.blowup ↘ Spec (.of R))
  let hPow := TauCeti.isEffectiveCartier_pow I.isEffectiveCartier_comap_blowupToBase (c - 1)
  exact InvertibleSheaf.isoTensorProductDualOfImageIdealSheaf _ hPow
    (I.imageIdealSheaf_twistedToUnit_canonicalBundleMap_blowup R n hI)

/-- **The Picard-group canonical bundle formula for a regular-center blowup.** Under the hypotheses
of `canonicalBundleIsoPullbackTensorDualExceptionalIdealPow`,
`[ω_{Bl_I X/R}] = π^* [ω_{X/R}] · [𝒪(E)]^{c - 1}` in `Pic(Bl_I X)`. -/
theorem mk_canonicalBundle_blowup {c : ℕ} (hI : I.IsLocallyRegular c) :
    haveI := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
    haveI := SmoothOfRelativeDimension.smooth n (I.blowup ↘ Spec (.of R))
    LineBundleClass.mk (I.blowup.canonicalBundle R n) =
      LineBundleClass.pullback I.blowupToBase (LineBundleClass.mk (X.canonicalBundle R n)) *
        I.blowupExceptionalClass ^ (c - 1) := by
  have := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
  have := SmoothOfRelativeDimension.smooth n (I.blowup ↘ Spec (.of R))
  have h := LineBundleClass.mk_eq_mk_iff.mpr
    ⟨I.canonicalBundleIsoPullbackTensorDualExceptionalIdealPow R n hI⟩
  simpa only [LineBundleClass.mk_tensorProduct, ← LineBundleClass.pullback_mk,
    ← LineBundleClass.inv_mk,
    LineBundleClass.mk_toInvertibleSheaf_pow I.isEffectiveCartier_comap_blowupToBase,
    ← inv_pow, ← blowupExceptionalClass_def] using h

end AlgebraicGeometry.Scheme.IdealSheafData
