/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Factorization
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Map
import TauCeti.AlgebraicGeometry.ProjectiveBundle.QuotientOfMap.Map

/-!
# Base change of projective bundles along an identification of the pulled-back module

Let `g : X ⟶ Y` be a morphism of schemes, `F` a quasi-coherent module on `Y` and `G` a
quasi-coherent module on `X` with an identification `e : g^* F ≅ G`. The projective bundle `P(G)`
is then the base change of `P(F)` along `g`, through the morphism
`P(G) ⟶ P(F)` (`TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.pullbackHomOfIso`):
the isomorphism `P(G) ≅ P(g^* F)` induced by `e`
(`TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi`), followed by the base
change `P(g^* F) ⟶ P(F)`
(`TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.pullbackHom`). It is used when `G`
is a module built on `X` in the same way as `F` is built on `Y`, such as an exterior power, and
only agrees with `g^* F` up to a canonical isomorphism.

The morphism `P(G) ⟶ P(F)` pulls every twisting sheaf `𝒪(m)` of `P(F)` back to `𝒪(m)` on `P(G)`,
through the comparisons of twisting sheaves along its two factors
(`TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.pullbackHomOfIsoTwistingSheafIso`).
For `m = 1` it carries the pullback of the tautological quotient of `P(F)` to the tautological
quotient of `P(G)` read through `e`
(`projectiveBundle.quotientOfMap_comp_pullbackHomOfIsoTwistingSheafIso_hom`),
combining the compatibilities of its two factors,
`projectiveBundle.pullbackHom_pullback_universalQuotient` and
`projectiveBundle.mapOfEpi_pullback_universalQuotient`.

## Main definitions

* `TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.pullbackHomOfIso g F G e`: the
  morphism `P(G) ⟶ P(F)` over `g`.
* `TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.pullbackHomOfIsoTwistingSheafIso`:
  the isomorphism `(P(G) ⟶ P(F))^* 𝒪(m) ≅ 𝒪(m)`.

## Main results

* `TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.isPullback_pullbackHomOfIso`: the
  morphism `P(G) ⟶ P(F)` and the structure morphisms form a cartesian square over `g`.
* `projectiveBundle.quotientOfMap_comp_pullbackHomOfIsoTwistingSheafIso_hom`:
  the identification of `𝒪(1)` along `P(G) ⟶ P(F)` carries the tautological quotient of `P(F)`
  to that of `P(G)`.

## References

* [The Stacks Project, Section 27.21, Projective bundles](https://stacks.math.columbia.edu/tag/01OA)
-/

public section

open CategoryTheory Limits

noncomputable section

universe u

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

open _root_.AlgebraicGeometry

variable {X Y : Scheme.{u}} (g : X ⟶ Y) (F : QuasicoherentSheaf Y) (G : QuasicoherentSheaf X)
  (e : ((QuasicoherentSheaf.pullback g).obj F).obj ≅ G.obj)

/-- The morphism `P(G) ⟶ P(F)` over `g : X ⟶ Y` attached to an identification `e : g^* F ≅ G`: the
isomorphism `P(G) ≅ P(g^* F)` induced by `e`, followed by the base change `P(g^* F) ⟶ P(F)` of the
projective bundle. -/
def pullbackHomOfIso : projectiveBundle X G.obj ⟶ projectiveBundle Y F.obj :=
  mapOfEpi (F := (QuasicoherentSheaf.pullback g).obj F) e.hom ≫ pullbackHom g F

/-- The morphism `pullbackHomOfIso g F G e` is `P(G) ≅ P(g^* F)` followed by
`P(g^* F) ⟶ P(F)`. -/
theorem pullbackHomOfIso_def :
    pullbackHomOfIso g F G e =
      mapOfEpi (F := (QuasicoherentSheaf.pullback g).obj F) e.hom ≫ pullbackHom g F :=
  (rfl)

/-- The morphism `P(G) ⟶ P(F)` lies over `g`. -/
@[reassoc (attr := simp)]
theorem pullbackHomOfIso_projection :
    pullbackHomOfIso g F G e ≫ projection Y F.obj = projection X G.obj ≫ g := by
  rw [pullbackHomOfIso_def, Category.assoc, pullbackHom_projection, mapOfEpi_projection_assoc]

/-- **The projective bundle of `G ≅ g^* F` is the base change of that of `F`.** The morphism
`P(G) ⟶ P(F)` and the structure morphisms form a cartesian square over `g`. -/
theorem isPullback_pullbackHomOfIso :
    IsPullback (projection X G.obj) (pullbackHomOfIso g F G e) g (projection Y F.obj) := by
  have h₀ : IsPullback (mapOfEpi (F := (QuasicoherentSheaf.pullback g).obj F) e.hom)
      (projection X G.obj) (projection X ((QuasicoherentSheaf.pullback g).obj F).obj) (𝟙 X) :=
    IsPullback.of_horiz_isIso ⟨(Category.comp_id _).trans (mapOfEpi_projection _)⟩
  simpa only [Category.id_comp, pullbackHomOfIso_def] using
    (h₀.paste_horiz (isPullback g F).flip).flip

/-- The identification of the pullback of `𝒪(m)` along `P(G) ⟶ P(F)` with `𝒪(m)`: the comparison
of twisting sheaves along the base change `P(g^* F) ⟶ P(F)`
(`projectiveBundle.pullbackHomTwistingSheafIso`), followed by the comparison along the isomorphism
`P(G) ≅ P(g^* F)` (`projectiveBundle.mapOfEpiTwistingSheafIso`), assembled along the
factorization `pullbackHomOfIso_def` by `Scheme.Modules.pullbackObjIsoOfEqComp`. -/
def pullbackHomOfIsoTwistingSheafIso (m : ℤ) :
    (Scheme.Modules.pullback (pullbackHomOfIso g F G e)).obj (twistingSheaf Y F.obj m).obj ≅
      (twistingSheaf X G.obj m).obj :=
  Scheme.Modules.pullbackObjIsoOfEqComp (pullbackHomOfIso_def g F G e)
    (pullbackHomTwistingSheafIso g F m)
    (mapOfEpiTwistingSheafIso (F := (QuasicoherentSheaf.pullback g).obj F) e.hom m)

/-- The identification of twisting sheaves along `P(G) ⟶ P(F)` is the composite of the
comparisons of twisting sheaves along its two factors. -/
theorem pullbackHomOfIsoTwistingSheafIso_hom (m : ℤ) :
    (pullbackHomOfIsoTwistingSheafIso g F G e m).hom =
      (Scheme.Modules.pullbackCongr (pullbackHomOfIso_def g F G e)).hom.app _ ≫
        (Scheme.Modules.pullbackComp (mapOfEpi (F := (QuasicoherentSheaf.pullback g).obj F) e.hom)
          (pullbackHom g F)).inv.app _ ≫
        (Scheme.Modules.pullback _).map (pullbackHomTwistingSheafHom g F m) ≫
        mapOfEpiTwistingSheafHom (F := (QuasicoherentSheaf.pullback g).obj F) e.hom m := by
  rw [pullbackHomOfIsoTwistingSheafIso, Scheme.Modules.pullbackObjIsoOfEqComp_hom,
    pullbackHomTwistingSheafIso_hom, mapOfEpiTwistingSheafIso_hom]

/-- **The comparison of twisting sheaves carries the tautological quotient of `P(F)` to that of
`P(G)`.** The invertible quotient of `(π_G ≫ g)^* F` attached to `P(G) ⟶ P(F)`, followed by the
identification of `𝒪(1)` along `P(G) ⟶ P(F)`, is `(π_G ≫ g)^* F ≅ π_G^* g^* F`, then the pullback
of `e : g^* F ≅ G`, then the tautological quotient `π_G^* G ⟶ 𝒪(1)` of `P(G)`. -/
@[reassoc]
theorem quotientOfMap_comp_pullbackHomOfIsoTwistingSheafIso_hom :
    quotientOfMap F (pullbackHomOfIso_projection g F G e) ≫
        (pullbackHomOfIsoTwistingSheafIso g F G e 1).hom =
      (Scheme.Modules.pullbackComp (projection X G.obj) g).inv.app F.obj ≫
        (Scheme.Modules.pullback (projection X G.obj)).map
          ((QuasicoherentSheaf.pullbackCompιIso g).inv.app F) ≫
        (Scheme.Modules.pullback (projection X G.obj)).map e.hom ≫ universalQuotient X G.obj := by
  -- Read the quotient over the factorization `P(G) ≅ P(g^* F) ⟶ P(F)`, then pull the tautological
  -- quotient back along the two factors in turn.
  have hb : (mapOfEpi (F := (QuasicoherentSheaf.pullback g).obj F) e.hom ≫ pullbackHom g F) ≫
      projection Y F.obj = projection X G.obj ≫ g := by
    rw [← pullbackHomOfIso_def, pullbackHomOfIso_projection]
  rw [pullbackHomOfIsoTwistingSheafIso_hom,
    quotientOfMap_congr_assoc F (pullbackHomOfIso_def g F G e) _ hb,
    Scheme.Modules.pullbackCongr_refl, Iso.refl_inv,
    NatTrans.id_app (Scheme.Modules.pullback (projection X G.obj ≫ g)) F.obj, Category.id_comp,
    quotientOfMap_comp_pullbackHom_assoc g F _ (mapOfEpi_projection _),
    ← mapOfEpiTwistingSheafIso_hom, quotientOfMap_mapOfEpi_comp_mapOfEpiTwistingSheafIso_hom]

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
