/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.RelativeProj.ClosedImmersion

/-!
# The canonical closed immersion of relative Proj into a projective bundle

Let `A` be a graded quasi-coherent algebra on `S` generated in degree one. The graded morphism
`Sym A₁ ⟶ A` extending the identity on `A₁` induces a closed immersion
`relativeProjToProjectiveBundle : Proj_S(A) ⟶ P(A₁)` over `S`. This expresses
`isClosedImmersion_relativeProjMap_gradedSymmetricAlgebraLift` in the projective bundle API.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra

open _root_.AlgebraicGeometry ProjectiveBundles projectiveBundle

variable {S : Scheme.{u}} (A : GradedQuasicoherentAlgebra S) (h : A.obj.IsGeneratedInDegreeOne)

/-- The canonical embedding of relative Proj into the projective bundle of its degree-one
part, induced by `Sym A₁ ⟶ A`. -/
noncomputable def relativeProjToProjectiveBundle :
    A.obj.relativeProj ⟶ projectiveBundle S (degreeOne.obj A).obj :=
  CommMon.relativeProjMap (gradedSymmetricAlgebraLift (𝟙 (degreeOne.obj A))).hom
    (A.irrelevant_le_map_gradedSymmetricAlgebraLift h)

/-- The embedding is the relative Proj map induced by the identity on the degree-one part. -/
theorem relativeProjToProjectiveBundle_def :
    A.relativeProjToProjectiveBundle h =
      CommMon.relativeProjMap (gradedSymmetricAlgebraLift (𝟙 (degreeOne.obj A))).hom
        (A.irrelevant_le_map_gradedSymmetricAlgebraLift h) :=
  (rfl)

/-- The canonical embedding of relative Proj lies over the base. -/
@[reassoc (attr := simp)]
theorem relativeProjToProjectiveBundle_projection :
    A.relativeProjToProjectiveBundle h ≫ projection S (degreeOne.obj A).obj =
      A.obj.relativeProjToBase := by
  rw [relativeProjToProjectiveBundle_def, projection_def S (degreeOne.obj A).obj]
  exact CommMon.relativeProjMap_relativeProjToBase _ _

/-- The map to the projective bundle of the degree-one part is a closed immersion. -/
instance isClosedImmersion_relativeProjToProjectiveBundle :
    IsClosedImmersion (A.relativeProjToProjectiveBundle h) := by
  rw [relativeProjToProjectiveBundle_def]
  exact A.isClosedImmersion_relativeProjMap_gradedSymmetricAlgebraLift h

end TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra
