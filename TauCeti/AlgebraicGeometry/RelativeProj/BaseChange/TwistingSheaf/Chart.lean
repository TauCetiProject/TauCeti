/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.RelativeProj.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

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
      (((pullback g).obj A).obj.relativeProjTwistingSheaf n) := by
  let B := ((pullback g).obj A).obj
  let φ := A.pullbackGradedSectionsGradedHom g hV
  let hφ := A.irrelevant_le_map_pullbackGradedSectionsGradedHom g hV U.property V.property
  let f := Proj.map φ hφ
  let i := A.obj.relativeProjCover.f U
  let k := B.relativeProjCover.f V
  have sq : k ≫ A.relativeProjPullbackHom g = f ≫ i :=
    A.relativeProjCover_f_relativeProjPullbackHom g V U hV
  let chartIso := Proj.pullbackTwistingSheafIso φ hφ
    (fun b : A.obj.gradedSectionsGrading U.toOpens 1 ↦ b.val) Subtype.property hU n
  let e := (Scheme.Modules.restrictFunctorIsoPullback i).symm.app
    (A.obj.relativeProjTwistingSheaf n) ≪≫ A.obj.restrictRelativeProjTwistingSheafIso n U
  let e' := (Scheme.Modules.restrictFunctorIsoPullback k).symm.app
    (B.relativeProjTwistingSheaf n) ≪≫ B.restrictRelativeProjTwistingSheafIso n V
  exact (Scheme.Modules.pullbackComp k (A.relativeProjPullbackHom g)).app _ ≪≫
    (Scheme.Modules.pullbackCongr sq).app _ ≪≫ (Scheme.Modules.pullbackComp f i).symm.app _ ≪≫
    (Scheme.Modules.pullback f).mapIso e ≪≫ chartIso ≪≫ e'.symm

end TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra
