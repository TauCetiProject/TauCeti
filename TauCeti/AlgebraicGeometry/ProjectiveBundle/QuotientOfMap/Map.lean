/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Map
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.QuotientOfMap.Basic

/-!
# The invertible quotient attached to the closed immersion of projective bundles

An epimorphism `q : F ⟶ G` of quasi-coherent modules on a scheme `S` induces a closed immersion
`P(G) ⟶ P(F)` over `S`
(`TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi`). The invertible quotient
of the pullback of `F` attached to this morphism is `q` followed by the tautological quotient of
`P(G)`.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

open _root_.AlgebraicGeometry

variable {S : Scheme.{u}} {F G : QuasicoherentSheaf S}

/-- The invertible quotient attached to the closed immersion `P(G) ⟶ P(F)` induced by an
epimorphism `q : F ⟶ G` is the pullback of `q` followed by the tautological quotient of `P(G)`. -/
@[reassoc]
theorem quotientOfMap_mapOfEpi_comp_mapOfEpiTwistingSheafIso_hom (q : F.obj ⟶ G.obj) [Epi q] :
    quotientOfMap F (mapOfEpi_projection q) ≫ (mapOfEpiTwistingSheafIso q 1).hom =
      (pullback (projection S G.obj)).map q ≫ universalQuotient S G.obj := by
  rw [mapOfEpiTwistingSheafIso_hom, quotientOfMap_def]
  simp only [Category.assoc]
  rw [mapOfEpi_pullback_universalQuotient]
  exact Iso.inv_hom_id_app_assoc _ _ _

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
