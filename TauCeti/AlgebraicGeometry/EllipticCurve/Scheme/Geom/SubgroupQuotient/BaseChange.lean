/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.SubgroupQuotient.AbelianScheme
import TauCeti.AlgebraicGeometry.Rigidity.GroupScheme

/-!
# Base change of the quotient as an abelian scheme

The natural isomorphism between the quotient of a base change and the base change of the
quotient identifies the zero sections and the descended group laws. Rigidity applies since
the functions on the quotient over every open of the base come from that open
(`SubgroupQuotient.isIso_structureMap_app`).
-/

public section

open CategoryTheory Limits MonObj AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom.SubgroupQuotient

variable {S : Scheme.{u}} {E : EllipticCurveGeom S} {I : E.carrier.IdealSheafData}
  (Q : E.SubgroupQuotient I) {S' : Scheme.{u}} {E' : EllipticCurveGeom S'}
  {g : E'.carrier ⟶ E.carrier} {f : S' ⟶ S} (hg : IsPullback g E'.structureMap E.structureMap f)
  (h₀ : E'.zero ≫ g = f ≫ E.zero) (Q' : E'.SubgroupQuotient (I.comap g))

/-- Pulling back the quotient abelian scheme along a morphism of bases agrees with taking
the quotient of the pulled-back family. The comparison on schemes is the unique map respecting
the two quotient projections. -/
noncomputable def baseChangeAbelianSchemeIso :
    Q'.toAbelianScheme ≅ Q.toAbelianScheme.baseChange f := by
  let e : Q'.toAbelianScheme.toOver ≅ (Q.toAbelianScheme.baseChange f).toOver :=
    Over.isoMk (Q.baseChangeIso hg h₀ rfl Q') (Q.baseChangeIso_hom_snd hg h₀ rfl Q')
  have : GeometricallyIntegral Q'.toAbelianScheme.toOver.hom := by
    rw [toAbelianScheme_toOver]
    exact Q'.geometricallyIntegral_structureMap
  have : IsMonHom e.hom := by
    apply isMonHom_of_one_hom_of_flat (fun V ↦ Q'.isIso_structureMap_app V.val) e.hom
    apply Over.OverMorphism.ext
    -- the units of the two group laws are the zero sections
    have hA : η[Q'.toAbelianScheme.toOver].left = Q'.zero := Q'.toAbelianScheme_zeroSection
    have hB : η[(Q.toAbelianScheme.baseChange f).toOver].left =
        pullback.lift (f ≫ Q.toAbelianScheme.zeroSection) (𝟙 S') _ :=
      Q.toAbelianScheme.zeroSection_baseChange f
    rw [Over.comp_left, hA, hB]
    simp only [toAbelianScheme_zeroSection]
    exact Q.zero_baseChangeIso_hom hg h₀ rfl Q'
  exact AbelianScheme.isoMk e

/-- The abelian-scheme base-change isomorphism has the canonical underlying scheme map. -/
@[simp]
theorem baseChangeAbelianSchemeIso_hom_left :
    (AbelianScheme.toOverHom (Q.baseChangeAbelianSchemeIso hg h₀ Q').hom).left =
      (Q.baseChangeIso hg h₀ rfl Q').hom := by
  simp only [baseChangeAbelianSchemeIso, AbelianScheme.toOverHom_isoMk_hom]
  exact Over.isoMk_hom_left _ _

end TauCeti.AlgebraicGeometry.EllipticCurveGeom.SubgroupQuotient
