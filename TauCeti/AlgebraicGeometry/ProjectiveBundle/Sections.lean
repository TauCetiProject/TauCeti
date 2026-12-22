/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic

/-!
# Affine charts of projective bundles via module sections

`sectionsProjIso` identifies the affine chart with the Proj of the symmetric algebra
of the sections of the module. Under these identifications, the transition maps of the charts are
induced by the restriction maps of the symmetric algebras of sections
(`relativeProjGluingData_map_sectionsProjIso_inv`).
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

open _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}}

variable (F : QuasicoherentSheaf S) {U : S.Opens} (hU : IsAffineOpen U)

/-- The projective spectrum of the symmetric algebra of sections agrees with that of the
graded algebra of sections over an affine open. -/
def sectionsProjIso :
    Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(S, U)
      ((Scheme.Modules.sectionsFunctor U).obj F.obj)) ≅
      Proj (((gradedSymmetricAlgebra S).obj F).obj.gradedSectionsGrading U) :=
  (Proj.mapIso (gradedSymmetricAlgebraSectionsGradedHom F hU)
    (gradedSymmetricAlgebraSectionsGradedHomInv F hU)
    (gradedSymmetricAlgebraSectionsGradedHomInv_rightInverse F hU)
    (gradedSymmetricAlgebraSectionsGradedHomInv_leftInverse F hU)).symm

/-- The forward map is induced by the inverse map on graded sections. -/
theorem sectionsProjIso_hom :
    (sectionsProjIso F hU).hom =
      Proj.map (gradedSymmetricAlgebraSectionsGradedHomInv F hU)
        (irrelevant_le_map_gradedSymmetricAlgebraSectionsGradedHomInv F hU) :=
  Proj.mapIso_inv _ _ _ _

/-- The inverse chart map is induced by the graded sections comparison. -/
theorem sectionsProjIso_inv :
    (sectionsProjIso F hU).inv =
      Proj.map (gradedSymmetricAlgebraSectionsGradedHom F hU)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _
          (gradedSymmetricAlgebraSectionsGradedHomInv_rightInverse F hU).surjective) :=
  Proj.mapIso_hom _ _ _ _

/-- The comparison respects the projection to the spectrum of the coefficient ring. -/
@[reassoc (attr := simp)]
theorem sectionsProjIso_hom_toSpecCoeff :
    (sectionsProjIso F hU).hom ≫
        Proj.toSpecCoeff (((gradedSymmetricAlgebra S).obj F).obj.gradedSectionsGrading U) =
      Proj.toSpecCoeff (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(S, U)
        ((Scheme.Modules.sectionsFunctor U).obj F.obj)) := by
  rw [← Iso.eq_inv_comp, sectionsProjIso_inv,
    Proj.map_toSpecCoeff _ _ _ (gradedSymmetricAlgebraSectionsGradedHom_algebraMap F hU)]

/-- Under the identifications of the sections of `Sym F` with `Sym Γ(F, -)` over affine opens,
restriction of sections along `j : U ⟶ V` is the graded ring map induced by the semilinear
restriction `Γ(F, V) → Γ(F, U)`. -/
private theorem sectionsGradedHom_comp_eq_symmetricAlgebraGradedMapₛₗ {U V : S.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (j : U ⟶ V) :
    (gradedSymmetricAlgebraSectionsGradedHomInv F hU).comp
        ((((gradedSymmetricAlgebra S).obj F).obj.restrictGradedSectionsGradedHom j).comp
          (gradedSymmetricAlgebraSectionsGradedHom F hV)) =
      LinearMap.symmetricAlgebraGradedMapₛₗ
        ((ModuleCat.semilinearMapAddEquiv (S.presheaf.map j.op).hom _ _).symm
          (PresheafOfModulesOfCommRing.map (R := S.presheaf) F.obj.val j.op)) := by
  refine GradedRingHom.ext fun x ↦ ?_
  refine (gradedSymmetricAlgebraSectionsGradedHomInv_apply F hU _).trans ?_
  refine (AlgEquiv.symm_apply_eq _).2 ?_
  refine (((gradedSymmetricAlgebra S).obj F).obj.restrictGradedSectionsGradedHom_apply j _).trans ?_
  refine (congrArg _ (gradedSymmetricAlgebraSectionsGradedHom_apply F hV _)).trans ?_
  exact (gradedSymmetricAlgebraSectionsEquiv_restrict F hV hU j _).trans
    (congrArg _ (LinearMap.symmetricAlgebraGradedMapₛₗ_apply _ x).symm)

/-- The map `Sym Γ(F, V) → Sym Γ(F, U)` induced by restriction of sections to a basic open `U` of
`V` maps the irrelevant ideal onto the irrelevant ideal, so that it induces a morphism of projective
spectra. -/
theorem irrelevant_le_map_symmetricAlgebraGradedMapₛₗ_restrict {U V : S.AffineZariskiSite}
    (i : U ⟶ V) :
    HomogeneousIdeal.irrelevant (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(S, U.toOpens)
        ((Scheme.Modules.sectionsFunctor U.toOpens).obj F.obj)) ≤
      (HomogeneousIdeal.irrelevant (TauCeti.SymmetricAlgebra.homogeneousSubmodule
        Γ(S, V.toOpens) ((Scheme.Modules.sectionsFunctor V.toOpens).obj F.obj))).map
        (LinearMap.symmetricAlgebraGradedMapₛₗ
          ((ModuleCat.semilinearMapAddEquiv
            (S.presheaf.map ((Scheme.AffineZariskiSite.toOpensFunctor S).map i).op).hom _ _).symm
            (PresheafOfModulesOfCommRing.map (R := S.presheaf) F.obj.val
              ((Scheme.AffineZariskiSite.toOpensFunctor S).map i).op))) := by
  refine (HomogeneousIdeal.irrelevant_le_map_comp
    (HomogeneousIdeal.irrelevant_le_map_comp
      (HomogeneousIdeal.irrelevant_le_map_of_surjective _
        (gradedSymmetricAlgebraSectionsGradedHomInv_rightInverse F V.property).surjective)
      (CommMon.irrelevant_le_map_restrictGradedSections_toOpensFunctor _ i))
    (irrelevant_le_map_gradedSymmetricAlgebraSectionsGradedHomInv F U.property)).trans_eq ?_
  exact congrArg (HomogeneousIdeal.map · _)
    (sectionsGradedHom_comp_eq_symmetricAlgebraGradedMapₛₗ F U.property V.property _)

/-- **The transition maps of the charts of `P(F)`.** Under `sectionsProjIso`, the transition map
from the chart of `P(F)` over a basic open `U` of `V` to the chart over `V` is the morphism of
projective spectra induced by the restriction of sections `Γ(F, V) → Γ(F, U)`. -/
@[reassoc]
theorem relativeProjGluingData_map_sectionsProjIso_inv {U V : S.AffineZariskiSite} (i : U ⟶ V) :
    ((gradedSymmetricAlgebra S).obj F).obj.relativeProjGluingData.functor.map i ≫
        (sectionsProjIso F V.property).inv =
      (sectionsProjIso F U.property).inv ≫
        Proj.map (LinearMap.symmetricAlgebraGradedMapₛₗ
          ((ModuleCat.semilinearMapAddEquiv
            (S.presheaf.map ((Scheme.AffineZariskiSite.toOpensFunctor S).map i).op).hom _ _).symm
            (PresheafOfModulesOfCommRing.map (R := S.presheaf) F.obj.val
              ((Scheme.AffineZariskiSite.toOpensFunctor S).map i).op)))
          (irrelevant_le_map_symmetricAlgebraGradedMapₛₗ_restrict F i) := by
  have hV := HomogeneousIdeal.irrelevant_le_map_of_surjective _
    (gradedSymmetricAlgebraSectionsGradedHomInv_rightInverse F V.property).surjective
  have hU := HomogeneousIdeal.irrelevant_le_map_of_surjective _
    (gradedSymmetricAlgebraSectionsGradedHomInv_rightInverse F U.property).surjective
  have hr := CommMon.irrelevant_le_map_restrictGradedSections_toOpensFunctor
    ((gradedSymmetricAlgebra S).obj F).obj i
  rw [sectionsProjIso_inv, sectionsProjIso_inv]
  refine (Proj.map_comp _ _ hV hr).symm.trans (Eq.trans ?_ (Proj.map_comp _ _ _ hU))
  refine Proj.map_congr (GradedRingHom.ext fun x ↦ ?_) _ _
  refine (((gradedSymmetricAlgebra S).obj F).obj.restrictGradedSectionsGradedHom_apply _ _).trans ?_
  refine (congrArg _ (gradedSymmetricAlgebraSectionsGradedHom_apply F V.property _)).trans ?_
  refine (gradedSymmetricAlgebraSectionsEquiv_restrict F V.property U.property _ _).trans ?_
  refine (congrArg _ (LinearMap.symmetricAlgebraGradedMapₛₗ_apply _ x).symm).trans ?_
  exact (gradedSymmetricAlgebraSectionsGradedHom_apply F U.property _).symm.trans
    (GradedRingHom.comp_apply _ _ x).symm

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
