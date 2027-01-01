/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Comap.Classified
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.RankOne.UniversalQuotient
public import TauCeti.AlgebraicGeometry.Modules.Epi
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.QuotientOfMap.Map

/-!
# Naturality of the identification of `G(1, E)` with `P(E)`

An epimorphism `p : E' ⟶ E` of quasi-coherent modules on a scheme `X` induces closed immersions
`G(1, E) ⟶ G(1, E')` (`AlgebraicGeometry.Scheme.Modules.Hom.grassmannianComap`) and `P(E) ⟶ P(E')`
(`TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi`). This file proves that the
isomorphisms `G(1, E) ≅ P(E)` intertwine them, and that so do their identifications of the pullback
of `𝒪(1)` with the classified quotient
(`AlgebraicGeometry.Scheme.Modules.Hom.projectiveBundleTwistIso`).

## Main results

* `AlgebraicGeometry.Scheme.Modules.Hom.mapOfEpi_grassmannianOneIso_inv` and
  `AlgebraicGeometry.Scheme.Modules.Hom.grassmannianComap_grassmannianOneIso_hom`: the two forms of
  the naturality square.
* `AlgebraicGeometry.Scheme.Modules.Hom.comp_mapOfEpi_grassmannianOneIso_inv`: the same square on
  points.
* `AlgebraicGeometry.Scheme.Modules.Hom.projectiveBundleTwistIso_comp_mapOfEpi_hom`: the
  identification of the pullback of `𝒪(1)` with the classified quotient is natural in `E`.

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
    haveI := p.epi_sheafOfModules
    projectiveBundle.mapOfEpi (F := ⟨E', inferInstance⟩) (G := ⟨E, inferInstance⟩) p ≫
        (grassmannianOneIso E').inv =
      (grassmannianOneIso E).inv ≫ p.grassmannianComap 1 := by
  have := p.epi_sheafOfModules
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
    haveI := p.epi_sheafOfModules
    p.grassmannianComap 1 ≫ (grassmannianOneIso E').hom =
      (grassmannianOneIso E).hom ≫
        projectiveBundle.mapOfEpi (F := ⟨E', inferInstance⟩) (G := ⟨E, inferInstance⟩) p :=
  ((Iso.inv_comp_eq _).1 ((Category.assoc _ _ _).symm.trans
    ((Iso.comp_inv_eq _).1 (Hom.mapOfEpi_grassmannianOneIso_inv p)).symm))

section Points

variable {T : Scheme.{u}} {g : T ⟶ X} {Q : FiniteLocallyFreeSheaf T}
  (q : (pullback g).obj E ⟶ Q.obj) [Epi q] (hk : ∀ x, Q.rank x = 1)
  (a : T ⟶ projectiveBundle X E)
  (h : a ≫ (grassmannianOneIso E).inv = q.grassmannianClassifyingHom hk)

include h in
/-- **`P(E) ⟶ P(E')` on points.** Let `a : T ⟶ P(E)` correspond, under `P(E) ≅ G(1, E)`, to the
point classifying an invertible quotient `q : g^* E ⟶ Q`. Then `a` followed by the closed immersion
`P(E) ⟶ P(E')` induced by an epimorphism `p : E' ⟶ E` corresponds to the point classifying
`g^* E' ⟶ g^* E ⟶ Q`. -/
theorem Hom.comp_mapOfEpi_grassmannianOneIso_inv :
    haveI := p.epi_sheafOfModules
    (a ≫ projectiveBundle.mapOfEpi (F := ⟨E', inferInstance⟩) (G := ⟨E, inferInstance⟩) p) ≫
        (grassmannianOneIso E').inv =
      ((pullback g).map p ≫ q).grassmannianClassifyingHom hk := by
  rw [Category.assoc, Hom.mapOfEpi_grassmannianOneIso_inv, reassoc_of% h,
    Hom.grassmannianClassifyingHom_grassmannianComap]

/-- **The comparison of `𝒪(1)` with the classified quotient is natural in `E`.** In the situation of
`Hom.comp_mapOfEpi_grassmannianOneIso_inv`, the identification of
`(a ≫ (P(E) ⟶ P(E')))^* 𝒪(1)` with `Q` is the identification of `a^* 𝒪(1)` with `Q`, through
`(a ≫ (P(E) ⟶ P(E')))^* 𝒪(1) ≅ a^* (P(E) ⟶ P(E'))^* 𝒪(1)` and the comparison of twisting sheaves
`projectiveBundle.mapOfEpiTwistingSheafHom p 1 : (P(E) ⟶ P(E'))^* 𝒪(1) ⟶ 𝒪(1)`. -/
@[reassoc]
theorem Hom.projectiveBundleTwistIso_comp_mapOfEpi_hom :
    haveI := p.epi_sheafOfModules
    (((pullback g).map p ≫ q).projectiveBundleTwistIso hk
        (a ≫ projectiveBundle.mapOfEpi (F := ⟨E', inferInstance⟩) (G := ⟨E, inferInstance⟩) p)
        (p.comp_mapOfEpi_grassmannianOneIso_inv q hk a h)).hom =
      (pullbackComp a (projectiveBundle.mapOfEpi (F := ⟨E', inferInstance⟩)
          (G := ⟨E, inferInstance⟩) p)).inv.app _ ≫
        (pullback a).map (projectiveBundle.mapOfEpiTwistingSheafHom (F := ⟨E', inferInstance⟩)
          (G := ⟨E, inferInstance⟩) p 1) ≫
        (q.projectiveBundleTwistIso hk a h).hom := by
  have := p.epi_sheafOfModules
  have ha := q.comp_projection_of_comp_grassmannianOneIso_inv hk a h
  -- Both sides are characterized by their composite with the invertible quotient of `g^* E'`
  -- attached to `a ≫ (P(E) ⟶ P(E'))`, which is an epimorphism.
  refine (cancel_epi (projectiveBundle.quotientOfMap ⟨E', inferInstance⟩
    ((((pullback g).map p ≫ q).comp_projection_of_comp_grassmannianOneIso_inv hk _
      (p.comp_mapOfEpi_grassmannianOneIso_inv q hk a h))))).1 ?_
  have hp := projectiveBundle.quotientOfMap_mapOfEpi_comp_mapOfEpiTwistingSheafIso_hom
    (F := ⟨E', inferInstance⟩) (G := ⟨E, inferInstance⟩) p
  rw [projectiveBundle.mapOfEpiTwistingSheafIso_hom (F := ⟨E', inferInstance⟩)
    (G := ⟨E, inferInstance⟩) p 1] at hp
  rw [Hom.quotientOfMap_projectiveBundleTwistIso_hom]
  subst ha
  rw [projectiveBundle.quotientOfMap_comp_assoc ⟨E', inferInstance⟩ a
      (projectiveBundle.mapOfEpi_projection (F := ⟨E', inferInstance⟩) (G := ⟨E, inferInstance⟩) p),
    ← Functor.map_comp_assoc, hp, Functor.map_comp, Category.assoc, ← Functor.comp_map,
    ← NatTrans.naturality_assoc]
  refine congrArg (_ ≫ ·) ((Hom.quotientOfMap_projectiveBundleTwistIso_hom q hk a h).symm.trans ?_)
  rw [projectiveBundle.quotientOfMap_refl, Category.assoc]

end Points

end AlgebraicGeometry.Scheme.Modules
