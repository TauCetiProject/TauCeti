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
of the sections of the module.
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
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _
          (gradedSymmetricAlgebraSectionsGradedHomInv_leftInverse F hU).surjective) :=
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

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
