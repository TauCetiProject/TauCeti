/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
public import TauCeti.AlgebraicGeometry.Morphisms.Projective
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.ReesAlgebra
import TauCeti.AlgebraicGeometry.Blowup.Ample
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample

/-!
# Projectivity of blowups

For a finite-type ideal sheaf `I` on any scheme `X`, `Bl_I X ⟶ X` is projective. The map from
the symmetric algebra of `I` to its Rees algebra gives a closed immersion of the blowup into
the projective bundle of `I` over `X`.

The blowup `Proj R[It]` of `Spec R` along a finitely generated ideal `I = (f₁, …, fₙ)` is
projective over `R`: the Rees algebra `R[It]` is generated over `R` by the elements `fᵢ t` of
degree one, so the graded surjection `R[T₁, …, Tₙ] → R[It]`, `Tᵢ ↦ fᵢ t`, embeds `Proj R[It]` as a
closed subscheme of `ℙⁿ⁻¹_R` over `R`
(`Ideal.FG.isProjectiveOver_proj_reesAlgebra`).

For an ideal sheaf `I` on an arbitrary scheme `X`, the preimage of an affine open `U` in the blowup
`Bl_I X` is the blowup of `Spec Γ(X, U)` along `I(U)` (`IdealSheafData.isPullback_blowupChart`).
Hence, if `I(U)` is finitely generated, this preimage is projective over `Γ(X, U)`. When `I` is of
finite type this holds for every affine open of `X`: the blowup morphism `Bl_I X ⟶ X` is
projective locally over `X`. For affine `X` the whole blowup is projective over `Γ(X, ⊤)`.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.isProjective_blowupToBase`: the blowup morphism of
  a finite-type ideal sheaf is projective.
* `AlgebraicGeometry.Scheme.IdealSheafData.isProjectiveOver_preimage_blowupToBase`: for an affine
  open `U` of `X` with `I(U)` finitely generated, the preimage of `U` in the blowup is projective
  over `Γ(X, U)`.
* `AlgebraicGeometry.Scheme.IdealSheafData.isProjectiveOver_blowup_of_isAffine`: the blowup of an
  affine scheme along an ideal sheaf with finitely generated global ideal is projective over the
  ring of global sections.
* `AlgebraicGeometry.Scheme.IdealSheafData.isProjectiveOver_blowup`: the blowup of a projective
  scheme along a proper blowup morphism is projective over the base ring.

## References

* [The Stacks Project, Lemma 31.33.13, Tag 02NS](https://stacks.math.columbia.edu/tag/02NS):
  blowups along ideals of finite type are projective.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Section II.7, the blowup of a
  coherent sheaf of ideals and its projectivity.
* The QPainleve project (<https://github.com/q-painleve-lean/QPainleve>, Apache-2.0), file
  `QPainleve/AlgebraicGeometry/Blowup/Projective/Basic.lean`, whose projectivity statement for
  blowups of affine schemes is adapted here.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData)

open TauCeti.AlgebraicGeometry in
/-- The blowup along a finite-type ideal sheaf is projective over the original scheme. Its
projective presentation comes from the canonical graded map from the symmetric algebra of
the degree-one part of the Rees algebra to the Rees algebra. -/
@[stacks 02NS]
instance isProjective_blowupToBase [I.sheaf.IsFiniteType] : IsProjective I.blowupToBase := by
  have : (I.reesAlgebra.obj.X 1).IsFiniteType := by
    simpa only [I.reesAlgebra_obj_X, pow_one] using
      (inferInstance : I.sheaf.IsFiniteType)
  exact CommMon.isProjective_relativeProjToBase_of_isGeneratedInDegreeOne
    I.isGeneratedInDegreeOne_reesAlgebra

/-- **The blowup is projective over the affine opens of the base.** Let `U` be an affine open of
`X` on which the ideal `I(U)` is finitely generated. Then the preimage of `U` in the blowup
`Bl_I X`, a scheme over `Γ(X, U)` through the restriction of the blowup morphism, is projective
over `Γ(X, U)`. The structure morphism is taken as a hypothesis, so that the statement applies to
any `Over` instance agreeing with the restricted blowup morphism. -/
theorem isProjectiveOver_preimage_blowupToBase {U : X.Opens} (hU : IsAffineOpen U)
    (hI : (I.ideal ⟨U, hU⟩).FG) [(I.blowupToBase ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(X, U)))]
    (h : (I.blowupToBase ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(X, U)) =
      I.blowupToBase ∣_ U ≫ hU.isoSpec.hom) :
    (I.blowupToBase ⁻¹ᵁ U).toScheme.IsProjectiveOver Γ(X, U) := by
  let 𝒜 := reesAlgebra.grade (I.ideal ⟨U, hU⟩)
  let : (Proj 𝒜).Over (Spec (.of Γ(X, U))) := ⟨Proj.toSpecCoeff 𝒜⟩
  have : (Proj 𝒜).IsProjectiveOver Γ(X, U) := hI.isProjectiveOver_proj_reesAlgebra rfl
  -- The affine chart over `U` and the preimage of `U` are both pullbacks of the blowup along `U`.
  let e := (I.isPullback_blowupChart hU).isoIsPullback _ _
    (isPullback_morphismRestrict I.blowupToBase U)
  have he : e.hom ≫ I.blowupToBase ∣_ U = Proj.toSpecCoeff 𝒜 ≫ hU.isoSpec.inv :=
    IsPullback.isoIsPullback_hom_fst _ _ _ _
  have : e.inv.IsOver (Spec (.of Γ(X, U))) := by
    refine ⟨?_⟩
    rw [h, Iso.inv_comp_eq, reassoc_of% he, Iso.inv_hom_id, Category.comp_id]
    -- the structure morphism of the local instance on `Proj 𝒜` is `Proj.toSpecCoeff 𝒜`
    rfl
  exact Scheme.IsProjectiveOver.of_isClosedImmersion _ e.inv

/-- **The blowup of an affine scheme is projective.** If `X` is affine and the ideal `I(X)` of
global sections is finitely generated, then the blowup `Bl_I X`, a scheme over `Γ(X, ⊤)` through
the blowup morphism, is projective over `Γ(X, ⊤)`. The structure morphism is taken as a
hypothesis, so that the statement applies to any `Over` instance agreeing with the blowup
morphism. -/
theorem isProjectiveOver_blowup_of_isAffine [IsAffine X]
    (hI : (I.ideal ⟨⊤, isAffineOpen_top X⟩).FG) [I.blowup.Over (Spec (.of Γ(X, ⊤)))]
    (h : I.blowup ↘ Spec (.of Γ(X, ⊤)) = I.blowupToBase ≫ X.isoSpec.hom) :
    I.blowup.IsProjectiveOver Γ(X, ⊤) := by
  let : (I.blowupToBase ⁻¹ᵁ (⊤ : X.Opens)).toScheme.Over (Spec (.of Γ(X, ⊤))) :=
    ⟨I.blowupToBase ∣_ ⊤ ≫ (isAffineOpen_top X).isoSpec.hom⟩
  have hrestrict : (I.blowupToBase ⁻¹ᵁ (⊤ : X.Opens)).toScheme ↘ Spec (.of Γ(X, ⊤)) =
      I.blowupToBase ∣_ ⊤ ≫ (isAffineOpen_top X).isoSpec.hom := rfl
  have : (I.blowupToBase ⁻¹ᵁ (⊤ : X.Opens)).toScheme.IsProjectiveOver Γ(X, ⊤) :=
    I.isProjectiveOver_preimage_blowupToBase (isAffineOpen_top X) hI hrestrict
  let e := I.blowup.isoOfEq I.blowupToBase.preimage_top ≪≫ I.blowup.topIso
  have he : e.hom = (I.blowupToBase ⁻¹ᵁ (⊤ : X.Opens)).ι := by simp [e]
  have htop := (isAffineOpen_top X).isoSpec_hom_fromSpec
  rw [IsAffineOpen.fromSpec_top, Iso.comp_inv_eq] at htop
  have : e.inv.IsOver (Spec (.of Γ(X, ⊤))) := by
    refine ⟨?_⟩
    rw [hrestrict, htop, morphismRestrict_ι_assoc, h, ← he, Iso.inv_hom_id_assoc]
  exact Scheme.IsProjectiveOver.of_isClosedImmersion _ e.inv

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
