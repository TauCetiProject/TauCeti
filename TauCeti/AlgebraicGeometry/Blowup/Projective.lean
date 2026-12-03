/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic

/-!
# Blowups are projective over affine opens

The blowup `Proj R[It]` of `Spec R` along a finitely generated ideal `I = (f₁, …, fₙ)` is
projective over `R`: the Rees algebra `R[It]` is generated over `R` by the elements `fᵢ t` of
degree one, so the graded surjection `R[T₁, …, Tₙ] → R[It]`, `Tᵢ ↦ fᵢ t`, embeds `Proj R[It]` as a
closed subscheme of `ℙⁿ⁻¹_R` over `R`
(`AlgebraicGeometry.Scheme.isProjectiveOver_proj_of_subset_adjoin`).

For an ideal sheaf `I` on an arbitrary scheme `X`, the preimage of an affine open `U` in the blowup
`Bl_I X` is the blowup of `Spec Γ(X, U)` along `I(U)` (`IdealSheafData.isPullback_blowupChart`).
Hence, if `I(U)` is finitely generated, this preimage is projective over `Γ(X, U)`. When `I` is of
finite type this holds for every affine open of `X`: the blowup morphism `Bl_I X ⟶ X` is
projective locally over `X`. For affine `X` the whole blowup is projective over `Γ(X, ⊤)`.

## Main results

* `TauCeti.AlgebraicGeometry.isProjectiveOver_proj_reesAlgebra`: for a finitely generated ideal
  `I` of `R`, the scheme `Proj R[It]` is projective over `R`.
* `AlgebraicGeometry.Scheme.IdealSheafData.isProjectiveOver_preimage_blowupToBase`: for an affine
  open `U` of `X` with `I(U)` finitely generated, the preimage of `U` in the blowup is projective
  over `Γ(X, U)`.
* `AlgebraicGeometry.Scheme.IdealSheafData.isProjectiveOver_blowup_of_isAffine`: the blowup of an
  affine scheme along an ideal sheaf with finitely generated global ideal is projective over the
  ring of global sections.

## References

* [The Stacks Project, Lemma 31.33.13, Tag 02NS](https://stacks.math.columbia.edu/tag/02NS):
  blowups along ideals of finite type are projective.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Section II.7, the blowup of a
  coherent sheaf of ideals and its projectivity.
* The QPainleve project (<https://github.com/q-painleve-lean/QPainleve>, Apache-2.0), file
  `QPainleve/AlgebraicGeometry/Blowup/Projective/Basic.lean`, whose projectivity statements for
  `Proj R[It]` and for blowups of affine schemes are adapted here.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry reesAlgebra

variable {R : Type u} [CommRing R]

/-- **The blowup of an affine scheme along a finitely generated ideal is projective.** For a
finitely generated ideal `I` of `R`, the projective spectrum `Proj R[It]` of the Rees algebra, a
scheme over `R` through its coefficient morphism `Proj.toSpecCoeff`, is projective over `R`. The
structure morphism is taken as a hypothesis, so that the statement applies to any `Over` instance
agreeing with `Proj.toSpecCoeff`. -/
theorem isProjectiveOver_proj_reesAlgebra {I : Ideal R} (hI : I.FG)
    [(Proj (grade I)).Over (Spec (.of R))]
    (h : Proj (grade I) ↘ Spec (.of R) = Proj.toSpecCoeff (grade I)) :
    (Proj (grade I)).IsProjectiveOver R := by
  obtain ⟨F, hF⟩ := hI
  have hs : Ideal.span (Set.range fun x : (F : Set R) ↦ (x : R)) = I := by
    rw [Subtype.range_coe]
    exact hF
  refine Scheme.isProjectiveOver_proj_of_subset_adjoin R _ h
    (s := Set.range fun x : (F : Set R) ↦
      monomialDegreeOne (hs ▸ Ideal.subset_span ⟨x, rfl⟩ : (x : R) ∈ I))
    (Set.finite_range _) ?_ fun i _ ↦ ?_
  · rintro _ ⟨f, rfl⟩
    exact monomialDegreeOne_mem_grade _
  · rw [adjoin_range_monomialDegreeOne_eq_top hs]
    exact Set.subset_univ _

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

open TauCeti.AlgebraicGeometry

variable {X : Scheme.{u}} (I : X.IdealSheafData)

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
  have : (Proj 𝒜).IsProjectiveOver Γ(X, U) := isProjectiveOver_proj_reesAlgebra hI rfl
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
  let 𝒜 := reesAlgebra.grade (I.ideal ⟨⊤, isAffineOpen_top X⟩)
  let : (Proj 𝒜).Over (Spec (.of Γ(X, ⊤))) := ⟨Proj.toSpecCoeff 𝒜⟩
  have : (Proj 𝒜).IsProjectiveOver Γ(X, ⊤) := isProjectiveOver_proj_reesAlgebra hI rfl
  -- Over the affine open `⊤`, the affine chart is the whole blowup.
  let j := I.blowupChart (isAffineOpen_top X)
  have : IsIso (isAffineOpen_top X).fromSpec := by
    rw [IsAffineOpen.fromSpec_top]
    infer_instance
  have : IsIso j := (I.isPullback_blowupChart_fromSpec (isAffineOpen_top X)).isIso_snd_of_isIso
  have hj : j ≫ I.blowupToBase ≫ X.isoSpec.hom = Proj.toSpecCoeff 𝒜 := by
    rw [I.blowupChart_blowupToBase_assoc, IsAffineOpen.fromSpec_top, Iso.inv_hom_id,
      Category.comp_id]
  have : (inv j).IsOver (Spec (.of Γ(X, ⊤))) := by
    refine ⟨?_⟩
    rw [h, IsIso.inv_comp_eq, hj]
    -- the structure morphism of the local instance on `Proj 𝒜` is `Proj.toSpecCoeff 𝒜`
    rfl
  exact Scheme.IsProjectiveOver.of_isClosedImmersion _ (inv j)

end AlgebraicGeometry.Scheme.IdealSheafData
