/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.RelativeProj.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

/-!
# Twisting sheaves on the charts of a base-changed relative `Proj`

If the degree-one standard opens cover an affine chart of a relative `Proj`, the pullback
of a twist to a chart of its base change is the twist of the same degree there. The comparison
uses the base change of the ordinary projective spectrum and the restriction isomorphisms
for the source and target relative twisting sheaves.

Adapted from
[QPainleve's relative twisting sheaf comparison (Apache-2.0)](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/RelativeProj/TwistingSheaf/BaseChange.lean).
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra

open _root_.AlgebraicGeometry Scheme.AffineZariskiSite

universe u

variable {X Y : Scheme.{u}} (A : GradedQuasicoherentAlgebra Y) (g : X ⟶ Y)

/-- The two modules in the base-change comparison for `𝒪(n)` become isomorphic on the chart
over `V` when the degree-one standard opens cover the original chart over `U`. -/
noncomputable def relativeProjPullbackTwistingSheafChartIso
    {V : X.AffineZariskiSite} {U : Y.AffineZariskiSite} (hV : V.toOpens ≤ g ⁻¹ᵁ U.toOpens)
    (hU : (⨆ b : A.obj.gradedSectionsGrading U.toOpens 1,
      Proj.basicOpen (A.obj.gradedSectionsGrading U.toOpens) b.val) = ⊤) (n : ℤ) :
    (Scheme.Modules.pullback (((pullback g).obj A).obj.relativeProjCover.f V)).obj
      ((Scheme.Modules.pullback (A.relativeProjPullbackHom g)).obj
        (A.obj.relativeProjTwistingSheaf n)) ≅
    (Scheme.Modules.pullback (((pullback g).obj A).obj.relativeProjCover.f V)).obj
      (((pullback g).obj A).obj.relativeProjTwistingSheaf n) :=
  (Scheme.Modules.pullbackCompIsoOfCommSq
      ⟨A.relativeProjCover_f_relativeProjPullbackHom g V U hV⟩).app _ ≪≫
    (Scheme.Modules.pullback (Proj.map (A.pullbackGradedSectionsGradedHom g hV)
      (A.irrelevant_le_map_pullbackGradedSectionsGradedHom g hV U.property V.property))).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback (A.obj.relativeProjCover.f U)).symm.app
        (A.obj.relativeProjTwistingSheaf n) ≪≫ A.obj.restrictRelativeProjTwistingSheafIso n U) ≪≫
    Proj.pullbackTwistingSheafIso _ _
      (fun b : A.obj.gradedSectionsGrading U.toOpens 1 ↦ b.val) Subtype.property hU n ≪≫
    (((Scheme.Modules.restrictFunctorIsoPullback
      (((pullback g).obj A).obj.relativeProjCover.f V)).symm.app
        (((pullback g).obj A).obj.relativeProjTwistingSheaf n)) ≪≫
      ((pullback g).obj A).obj.restrictRelativeProjTwistingSheafIso n V).symm

/-- The chart isomorphism `relativeProjPullbackTwistingSheafChartIso` is the composite of the
commutative-square comparison of pullbacks, the restriction isomorphism on the chart over `U`,
the comparison `Proj.pullbackTwistingSheafMap` of ordinary twisting sheaves, and the inverse
restriction isomorphism on the chart over `V`. -/
@[simp]
theorem relativeProjPullbackTwistingSheafChartIso_hom
    {V : X.AffineZariskiSite} {U : Y.AffineZariskiSite} (hV : V.toOpens ≤ g ⁻¹ᵁ U.toOpens)
    (hU : (⨆ b : A.obj.gradedSectionsGrading U.toOpens 1,
      Proj.basicOpen (A.obj.gradedSectionsGrading U.toOpens) b.val) = ⊤) (n : ℤ) :
    (A.relativeProjPullbackTwistingSheafChartIso g hV hU n).hom =
      (Scheme.Modules.pullbackCompIsoOfCommSq
          ⟨A.relativeProjCover_f_relativeProjPullbackHom g V U hV⟩).hom.app _ ≫
        (Scheme.Modules.pullback (Proj.map (A.pullbackGradedSectionsGradedHom g hV)
          (A.irrelevant_le_map_pullbackGradedSectionsGradedHom g hV U.property V.property))).map
          ((Scheme.Modules.restrictFunctorIsoPullback (A.obj.relativeProjCover.f U)).inv.app
            (A.obj.relativeProjTwistingSheaf n) ≫
            (A.obj.restrictRelativeProjTwistingSheafIso n U).hom) ≫
        Proj.pullbackTwistingSheafMap (A.pullbackGradedSectionsGradedHom g hV)
          (A.irrelevant_le_map_pullbackGradedSectionsGradedHom g hV U.property V.property) n ≫
        (((pullback g).obj A).obj.restrictRelativeProjTwistingSheafIso n V).inv ≫
        (Scheme.Modules.restrictFunctorIsoPullback
          (((pullback g).obj A).obj.relativeProjCover.f V)).hom.app
          (((pullback g).obj A).obj.relativeProjTwistingSheaf n) := by
  rw [← Proj.pullbackTwistingSheafIso_hom _ _
    (fun b : A.obj.gradedSectionsGrading U.toOpens 1 ↦ b.val) Subtype.property hU]
  rfl

end TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra
