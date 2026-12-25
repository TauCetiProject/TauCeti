/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Projection
import TauCeti.AlgebraicGeometry.Modules.Pullback.Factorization
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

/-!
# Charts of a projective bundle over affine opens of the base

Let `E` be a quasi-coherent module on a scheme `S` and `π : P(E) ⟶ S` its projective bundle. Over
an affine open `U` of `S` the projective bundle is the projective spectrum of the symmetric algebra
of the sections `Γ(E, U)`. This file records the resulting open immersion
`Proj (Sym Γ(E, U)) ⟶ P(E)`, which is the base change of `Spec Γ(S, U) ⟶ S` along `π`, and
identifies the pullback of `𝒪(n)` along it with the twisting sheaf `𝒪(n)` of the projective
spectrum. When `Γ(E, U)` is free of finite rank, this reduces questions on `P(E)` that are local on
`S` to projective space over a ring.

## Main definitions

In the namespace `TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle`:

* `projectionChart hU`: the open immersion `Proj (Sym Γ(E, U)) ⟶ P(E)` over an affine open `U`.
* `pullbackProjectionChartTwistingSheafIso hU n`: the pullback of `𝒪(n)` along
  `projectionChart hU` is the twisting sheaf `𝒪(n)` of `Proj (Sym Γ(E, U))`.

## Main results

* `isPullback_projectionChart`: the chart is the base change of `Spec Γ(S, U) ⟶ S`.
* `opensRange_projectionChart`: the image of the chart is the preimage of `U`.
* `projectionChart_eq_projMap_comp_relativeProjCover_f`: comparison with the chart of the relative
  `Proj` of `Sym E`.
* `pullbackProjectionChartTwistingSheafIso_hom_app_pullbackSections`: the comparison of twisting
  sheaves on pulled-back sections.

## References

* [The Stacks Project, Section 27.21, Projective bundles](https://stacks.math.columbia.edu/tag/01OA)
* A. Grothendieck, *EGA III₁*, proof of Proposition 2.1.15, for the reduction to an affine base.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

open _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {E : S.Modules} [E.IsQuasicoherent] {U : S.Opens}

/-- The chart `Proj (Sym Γ(E, U)) ⟶ P(E)` of a projective bundle over an affine open `U` of the
base: the inverse of `projectionChartIso`, followed by the inclusion of the preimage of `U`. -/
def projectionChart (hU : IsAffineOpen U) :
    Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(S, U)
      ((Scheme.Modules.sectionsFunctor U).obj E)) ⟶ projectiveBundle S E :=
  (projectionChartIso hU).inv ≫ (projection S E ⁻¹ᵁ U).ι

/-- The isomorphism `projectionChartIso` followed by the chart is the inclusion of the preimage of
`U`. -/
-- `simp↓`, as `simp` would otherwise first rewrite the sections functor inside the source.
@[reassoc (attr := simp↓)]
theorem projectionChartIso_hom_projectionChart (hU : IsAffineOpen U) :
    (projectionChartIso (E := E) hU).hom ≫ projectionChart hU = (projection S E ⁻¹ᵁ U).ι :=
  Iso.hom_inv_id_assoc _ _

instance isOpenImmersion_projectionChart (hU : IsAffineOpen U) :
    IsOpenImmersion (projectionChart (E := E) hU) :=
  inferInstanceAs (IsOpenImmersion ((projectionChartIso hU).inv ≫ (projection S E ⁻¹ᵁ U).ι))

/-- The image of the chart over `U` is the preimage of `U`. -/
@[simp↓]
theorem opensRange_projectionChart (hU : IsAffineOpen U) :
    (projectionChart (E := E) hU).opensRange = projection S E ⁻¹ᵁ U :=
  (Scheme.Hom.opensRange_comp_of_isIso (projectionChartIso hU).inv
    (projection S E ⁻¹ᵁ U).ι).trans (Scheme.Opens.opensRange_ι _)

/-- **The chart of a projective bundle over an affine open `U`** is the base change of
`Spec Γ(S, U) ⟶ S` along the projection. -/
theorem isPullback_projectionChart (hU : IsAffineOpen U) :
    IsPullback (projectionChart (E := E) hU)
      (TauCeti.SymmetricAlgebra.projToSpec Γ(S, U) ((Scheme.Modules.sectionsFunctor U).obj E))
      (projection S E) hU.fromSpec := by
  refine (isPullback_morphismRestrict (projection S E) U).flip.of_iso (projectionChartIso hU)
    (Iso.refl _) hU.isoSpec (Iso.refl _) ?_ (projectionChartIso_hom_comp_projToSpec hU).symm ?_ ?_
  · exact (Category.comp_id _).trans (projectionChartIso_hom_projectionChart hU).symm
  · simp
  · simp

/-- The chart lies over the inclusion of `U`. -/
@[reassoc (attr := simp↓)]
theorem projectionChart_projection (hU : IsAffineOpen U) :
    projectionChart (E := E) hU ≫ projection S E =
      TauCeti.SymmetricAlgebra.projToSpec Γ(S, U) ((Scheme.Modules.sectionsFunctor U).obj E) ≫
        hU.fromSpec :=
  (isPullback_projectionChart hU).w

/-- The chart over `U` is the chart `chart S E ⟨U, hU⟩` of the relative `Proj` of `Sym E` over `U`,
through the identification of the graded sections of `Sym E` over `U` with `Sym Γ(E, U)`. -/
theorem projectionChart_eq_projMap_comp_relativeProjCover_f (hU : IsAffineOpen U) :
    projectionChart (E := E) hU =
      Proj.map (gradedSymmetricAlgebraSectionsGradedHomInv ⟨E, inferInstance⟩ hU)
        (irrelevant_le_map_gradedSymmetricAlgebraSectionsGradedHomInv ⟨E, inferInstance⟩ hU) ≫
      (symAlg S E).relativeProjCover.f ⟨U, hU⟩ :=
  (cancel_epi (projectionChartIso hU).hom).mp <|
    (projectionChartIso_hom_projectionChart hU).trans <|
      (projectionChartIso_hom_sectionsProjIso_hom_chart hU).symm.trans <|
        congrArg (fun g ↦ (projectionChartIso hU).hom ≫ g ≫ _)
          (sectionsProjIso_hom ⟨E, inferInstance⟩ hU)

section TwistingSheaf

variable (hU : IsAffineOpen U) (n : ℤ)

/-- **The twisting sheaves of a projective bundle in a chart**: the pullback of `𝒪(n)` to the chart
over an affine open `U` is the twisting sheaf `𝒪(n)` of `Proj (Sym Γ(E, U))`. It is determined by
`pullbackProjectionChartTwistingSheafIso_hom_app_pullbackSections`. -/
def pullbackProjectionChartTwistingSheafIso :
    (Scheme.Modules.pullback (projectionChart hU)).obj (twistingSheaf S E n).obj ≅
      Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(S, U)
        ((Scheme.Modules.sectionsFunctor U).obj E)) n :=
  Scheme.Modules.pullbackObjIsoOfEqComp (projectionChart_eq_projMap_comp_relativeProjCover_f hU)
    ((symAlg S E).pullbackRelativeProjTwistingSheafIso n ⟨U, hU⟩) <|
      Proj.pullbackTwistingSheafIso _ _
        (fun f : (symAlg S E).gradedSectionsGrading U 1 ↦ (f : DirectSum ℕ _)) (fun f ↦ f.property)
        (Proj.iSup_basicOpen_eq_top_of_adjoin_eq_top _ (CommMon.isGeneratedInDegreeOne_iff.mp
          (isGeneratedInDegreeOne_gradedSymmetricAlgebra ⟨E, inferInstance⟩) U hU)) n

/-- The isomorphism `pullbackProjectionChartTwistingSheafIso` sends the pullback of a section `s` of
`𝒪(n)` to the component of `s` on the chart of the relative `Proj` of `Sym E`, carried to
`Proj (Sym Γ(E, U))` by the identification of the graded sections of `Sym E` over `U` with
`Sym Γ(E, U)`. -/
@[simp↓]
theorem pullbackProjectionChartTwistingSheafIso_hom_app_pullbackSections
    (W : (projectiveBundle S E).Opens) (s : Γ((twistingSheaf S E n).obj, W)) :
    (pullbackProjectionChartTwistingSheafIso hU n).hom.app (projectionChart hU ⁻¹ᵁ W)
      ((projectionChart hU).pullbackSections (twistingSheaf S E n).obj W s) =
      Proj.twistingSheaf.comap
        (gradedSymmetricAlgebraSectionsGradedHomInv ⟨E, inferInstance⟩ hU)
        (irrelevant_le_map_gradedSymmetricAlgebraSectionsGradedHomInv ⟨E, inferInstance⟩ hU)
        (congrArg (· ⁻¹ᵁ W) (projectionChart_eq_projMap_comp_relativeProjCover_f hU)).le
        ((((symAlg S E).relativeProjTwistingSheafGlueData n).π ⟨U, hU⟩).app W s) := by
  refine (Scheme.Modules.pullbackObjIsoOfEqComp_hom_app_pullbackSections _ _ _ W s).trans ?_
  rw [Proj.pullbackTwistingSheafIso_hom]
  refine (congrArg _ ((Proj.pullbackTwistingSheafMap_app_pullbackSections _ _ _ _ _).trans
    (congrArg _ ((symAlg S E).pullbackRelativeProjTwistingSheafIso_hom_app_pullbackSections
      n ⟨U, hU⟩ W s)))).trans ?_
  exact Proj.twistingSheaf.res_comap ..

end TwistingSheaf

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
