/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Comap.Classified
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.RankOne.UniversalQuotient
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.QuotientOfMap.Map

/-!
# Naturality of the identification of `G(1, E)` with `P(E)`

An epimorphism `p : E' ⟶ E` of quasi-coherent modules on a scheme `X` induces closed immersions
`G(1, E) ⟶ G(1, E')` (`AlgebraicGeometry.Scheme.Modules.Hom.grassmannianComap`) and `P(E) ⟶ P(E')`
(`TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi`). This file proves that the
isomorphisms `G(1, E) ≅ P(E)` intertwine them.

## Main results

* `AlgebraicGeometry.Scheme.Modules.Hom.mapOfEpi_grassmannianOneIso_inv` and
  `AlgebraicGeometry.Scheme.Modules.Hom.grassmannianComap_grassmannianOneIso_hom`: the two forms of
  the naturality square.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {E E' : X.Modules} [E.IsQuasicoherent] [E'.IsQuasicoherent]
  (p : E' ⟶ E) [Epi p]

/-- **`P(E) ≅ G(1, E)` is natural in `E`.** For an epimorphism `p : E' ⟶ E`, it intertwines the
closed immersions `P(E) ⟶ P(E')` and `G(1, E) ⟶ G(1, E')` induced by `p`. -/
@[reassoc]
theorem Hom.mapOfEpi_grassmannianOneIso_inv :
    haveI : Epi (C := SheafOfModules X.ringCatSheaf) p := ‹Epi p›
    projectiveBundle.mapOfEpi (F := ⟨E', inferInstance⟩) (G := ⟨E, inferInstance⟩) p ≫
        (grassmannianOneIso E').inv =
      (grassmannianOneIso E).inv ≫ p.grassmannianComap 1 := by
  have : Epi (C := SheafOfModules X.ringCatSheaf) p := ‹Epi p›
  rw [grassmannianOneIso_inv_eq_grassmannianClassifyingHom (E := E),
    Hom.grassmannianClassifyingHom_grassmannianComap]
  refine Hom.comp_grassmannianOneIso_inv _ _ _
    (projectiveBundle.mapOfEpi_projection (F := ⟨E', inferInstance⟩) (G := ⟨E, inferInstance⟩) p)
    (projectiveBundle.mapOfEpiTwistingSheafIso
      (F := ⟨E', inferInstance⟩) (G := ⟨E, inferInstance⟩) p 1) ?_
  exact projectiveBundle.quotientOfMap_mapOfEpi_comp_mapOfEpiTwistingSheafIso_hom
    (F := ⟨E', inferInstance⟩) (G := ⟨E, inferInstance⟩) p

/-- The isomorphisms `G(1, E) ≅ P(E)` intertwine the closed immersions `G(1, E) ⟶ G(1, E')` and
`P(E) ⟶ P(E')` induced by an epimorphism `p : E' ⟶ E`. -/
@[reassoc]
theorem Hom.grassmannianComap_grassmannianOneIso_hom :
    haveI : Epi (C := SheafOfModules X.ringCatSheaf) p := ‹Epi p›
    p.grassmannianComap 1 ≫ (grassmannianOneIso E').hom =
      (grassmannianOneIso E).hom ≫
        projectiveBundle.mapOfEpi (F := ⟨E', inferInstance⟩) (G := ⟨E, inferInstance⟩) p :=
  ((Iso.inv_comp_eq _).1 ((Category.assoc _ _ _).symm.trans
    ((Iso.comp_inv_eq _).1 (Hom.mapOfEpi_grassmannianOneIso_inv p)).symm))

end AlgebraicGeometry.Scheme.Modules
