/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier
public import TauCeti.AlgebraicGeometry.Blowup.TwistingSheaf
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
import TauCeti.AlgebraicGeometry.Blowup.Projective
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample

/-!
# Relative ampleness of the exceptional ideal

For the blowup of a scheme `X` along an ideal sheaf `I`, the exceptional ideal is an invertible
sheaf. It is relatively ample over `X` if and only if the blowup morphism is quasi-compact. Over
each affine open of `X` it becomes the twisting sheaf `𝒪(1)` of the affine Rees blowup.
Consequently, the blowup of a projective scheme along an ideal sheaf whose blowup morphism is
proper is again projective (`AlgebraicGeometry.Scheme.IdealSheafData.isProjectiveOver_blowup`).

## References

* [The Stacks Project, Lemma 31.33.13](https://stacks.math.columbia.edu/tag/02NS), for blowups of
  finite-type ideals.
* [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
  `QPainleve/AlgebraicGeometry/Blowup/Ample.lean`, for relative ampleness of the exceptional ideal.
-/

public section

open CategoryTheory TopologicalSpace TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The exceptional ideal of a blowup is relatively ample exactly when the blowup morphism is
quasi-compact. In particular, it is relatively ample for an ideal of finite type. -/
theorem isRelativelyAmple_comap_blowupToBase_iff :
    (LineBundleClass.mk I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf).IsRelativelyAmple
      I.blowupToBase ↔ QuasiCompact I.blowupToBase := by
  refine ⟨LineBundleClass.IsRelativelyAmple.quasiCompact, fun _ ↦ ⟨fun U hU ↦ ?_⟩⟩
  let e := (I.isPullback_blowupChart hU).isoIsPullback _ _
    (isPullback_morphismRestrict I.blowupToBase U)
  have he : e.hom ≫ (I.blowupToBase ⁻¹ᵁ U).ι = I.blowupChart hU :=
    (I.isPullback_blowupChart hU).isoIsPullback_hom_snd _ _ _
  have : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp hU.isCompact
  have : CompactSpace (I.blowupToBase ⁻¹ᵁ U).toScheme :=
    QuasiCompact.compactSpace_of_compactSpace (I.blowupToBase ∣_ U)
  have : CompactSpace (Proj (reesAlgebra.grade (I.ideal ⟨U, hU⟩))) :=
    QuasiCompact.compactSpace_of_compactSpace e.hom
  apply (LineBundleClass.isAmple_pullback_iff_of_isIso e.hom _).mp
  rw [LineBundleClass.pullback_comp, he]
  -- The restricted exceptional ideal is the exceptional ideal of the affine Rees blowup.
  have hEq := I.comap_blowupChart_comap_blowupToBase hU
  rw [← affineBlowupExceptionalIdeal_def] at hEq
  have hCartier : ((I.comap I.blowupToBase).comap (I.blowupChart hU)).IsEffectiveCartier :=
    hEq ▸ isEffectiveCartier_affineBlowupExceptionalIdeal (I.ideal ⟨U, hU⟩)
  rw [I.isEffectiveCartier_comap_blowupToBase.pullback_mk_toInvertibleSheaf hCartier]
  rw [LineBundleClass.mk_toInvertibleSheaf_congr hCartier _ hEq]
  exact isAmple_affineBlowupExceptionalIdeal

/-- The exceptional ideal of the blowup of a finite-type ideal sheaf is relatively ample over
the original scheme. -/
theorem isRelativelyAmple_comap_blowupToBase [I.sheaf.IsFiniteType] :
    (LineBundleClass.mk I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf).IsRelativelyAmple
      I.blowupToBase := by
  exact I.isRelativelyAmple_comap_blowupToBase_iff.mpr inferInstance

/-- **The blowup of a projective scheme along a proper blowup morphism is projective.**
In particular, this applies when the ideal sheaf is of finite type (the blowup morphism is then
projective by `isProjective_blowupToBase`, hence proper) or the base scheme is locally Noetherian
(`isProper_blowupToBase_of_isLocallyNoetherian`). -/
theorem isProjectiveOver_blowup (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
    [X.IsProjectiveOver R] [I.blowup.Over (Spec (.of R))] [I.blowupToBase.IsOver (Spec (.of R))]
    [IsProper I.blowupToBase] : I.blowup.IsProjectiveOver R :=
  Scheme.IsProjectiveOver.of_isRelativelyAmple R I.blowupToBase
    (I.isRelativelyAmple_comap_blowupToBase_iff.mpr inferInstance)

end AlgebraicGeometry.Scheme.IdealSheafData
