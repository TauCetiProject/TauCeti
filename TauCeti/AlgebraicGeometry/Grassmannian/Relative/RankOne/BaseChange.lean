/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Comap.Pullback
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.RankOne.UniversalQuotient
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange

/-!
# Base change of the identification of `G(1, F)` with `P(F)`

Let `g : Y ⟶ X` be a morphism of schemes and `F` a quasi-coherent module on `X`. The relative
Grassmannian `G(1, F)` and the projective bundle `P(F)` both commute with base change along `g`,
through the comparisons `G(1, g^* F) ⟶ G(1, F)`
(`AlgebraicGeometry.Scheme.Modules.Hom.grassmannianPullbackHom`, applied to the identification of
`g^* F` as a quasi-coherent sheaf with the pullback of the underlying module) and
`P(g^* F) ⟶ P(F)` (`TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.pullbackHom`).
This file proves that the isomorphisms `G(1, F) ≅ P(F)`
(`AlgebraicGeometry.Scheme.Modules.grassmannianOneIso`) intertwine these comparisons, and that so
do their identifications of the pullback of `𝒪(1)` with the classified quotient
(`AlgebraicGeometry.Scheme.Modules.Hom.projectiveBundleTwistIso`).

Both composites `P(g^* F) ⟶ G(1, F)` are classifying morphisms. The comparison `P(g^* F) ⟶ P(F)`
pulls the tautological quotient of `P(F)` back to that of `P(g^* F)`
(`projectiveBundle.pullbackHom_pullback_universalQuotient`),
and the comparison `G(1, g^* F) ⟶ G(1, F)` sends the point classifying a quotient of `t^* g^* F`
to the point classifying the same quotient of `(t ≫ g)^* F`
(`AlgebraicGeometry.Scheme.Modules.Hom.grassmannianClassifyingHom_grassmannianPullbackHom`). So both
classify the tautological quotient of `P(g^* F)`, read as a quotient of the pullback of `F`. The
comparison of the twisting sheaves is then determined by its composite with the invertible quotient
attached to a point, which is an epimorphism
(`TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.quotientOfMap_comp_pullbackHom`).

## Main results

* `AlgebraicGeometry.Scheme.Hom.projectiveBundlePullbackHom_grassmannianOneIso_inv` and
  `AlgebraicGeometry.Scheme.Hom.grassmannianPullbackHom_grassmannianOneIso_hom`: the two forms of
  the base change square.
* `AlgebraicGeometry.Scheme.Modules.Hom.comp_projectiveBundlePullbackHom_grassmannianOneIso_inv`:
  the same square on points.
* `Hom.projectiveBundleTwistIso_comp_projectiveBundlePullbackHom_hom`, in the namespace
  `AlgebraicGeometry.Scheme.Modules`: the identification of the pullback of `𝒪(1)` with the
  classified quotient commutes with base change.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7.
* [The Stacks Project, Section 27.21, Projective bundles](https://stacks.math.columbia.edu/tag/01OA)
-/

public section

noncomputable section

universe u

open CategoryTheory Limits TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (g : Y ⟶ X) (F : QuasicoherentSheaf X)

/-- **`P(F) ≅ G(1, F)` commutes with base change.** For `g : Y ⟶ X`, the isomorphisms
`P(F) ≅ G(1, F)` and `P(g^* F) ≅ G(1, g^* F)` intertwine the base change comparisons
`P(g^* F) ⟶ P(F)` and `G(1, g^* F) ⟶ G(1, F)`. The latter is induced by the identification of
`g^* F` with the pullback of the underlying module of `F`; both comparisons form cartesian squares
over `g` (`TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.isPullback` and
`AlgebraicGeometry.Scheme.Modules.Hom.isPullback_grassmannianPullbackHom`). -/
@[reassoc]
theorem projectiveBundlePullbackHom_grassmannianOneIso_inv :
    haveI : Epi (C := Y.Modules) ((QuasicoherentSheaf.pullbackCompιIso g).app F).inv :=
      (inferInstance : Epi ((QuasicoherentSheaf.pullbackCompιIso g).app F).inv)
    projectiveBundle.pullbackHom g F ≫ (Modules.grassmannianOneIso F.obj).inv =
      (Modules.grassmannianOneIso ((QuasicoherentSheaf.pullback g).obj F).obj).inv ≫
        Modules.Hom.grassmannianPullbackHom (f := g) (E := F.obj)
          (F := ((QuasicoherentSheaf.pullback g).obj F).obj)
          ((QuasicoherentSheaf.pullbackCompιIso g).app F).inv 1 := by
  have : Epi (C := Y.Modules) ((QuasicoherentSheaf.pullbackCompιIso g).app F).inv :=
    (inferInstance : Epi ((QuasicoherentSheaf.pullbackCompιIso g).app F).inv)
  -- `P(g^* F) ⟶ P(F)` pulls the tautological quotient of `P(F)` back to that of `P(g^* F)`.
  have h := projectiveBundle.pullbackHom_pullback_universalQuotient g F
  have := Functor.preservesEpimorphisms_of_adjunction
    (Modules.pullbackPushforwardAdjunction (projectiveBundle.projection Y
      ((QuasicoherentSheaf.pullback g).obj F).obj))
  have hq := epi_comp' (((Modules.pullbackComp (projectiveBundle.projection Y
      ((QuasicoherentSheaf.pullback g).obj F).obj) g).app F.obj).isIso_inv.epi_of_iso)
    (epi_comp' (Functor.map_epi (Modules.pullback (projectiveBundle.projection Y
      ((QuasicoherentSheaf.pullback g).obj F).obj)) (X := (Modules.pullback g).obj F.obj)
        (Y := ((QuasicoherentSheaf.pullback g).obj F).obj)
        ((QuasicoherentSheaf.pullbackCompιIso g).app F).inv)
      (projectiveBundle.epi_universalQuotient Y ((QuasicoherentSheaf.pullback g).obj F).obj))
  rw [← projectiveBundle.pullbackHomTwistingSheafIso_hom] at h
  -- So both sides classify the tautological quotient of `P(g^* F)`, read as a quotient of the
  -- pullback of `F` along `P(g^* F) ⟶ Y ⟶ X`.
  refine Eq.trans ?_ ((congrArg (· ≫ _)
    (Modules.grassmannianOneIso_inv_eq_grassmannianClassifyingHom _)).trans
    (Modules.Hom.grassmannianClassifyingHom_grassmannianPullbackHom _ _ _)).symm
  exact @Modules.Hom.comp_grassmannianOneIso_inv _ _ _ _ _ _ _ hq _ _
    (projectiveBundle.pullbackHom_projection g F)
    (projectiveBundle.pullbackHomTwistingSheafIso g F 1) h

/-- **`G(1, F) ≅ P(F)` commutes with base change**, in the form: `G(1, g^* F) ⟶ G(1, F) ≅ P(F)`
is `G(1, g^* F) ≅ P(g^* F) ⟶ P(F)`. -/
@[reassoc]
theorem grassmannianPullbackHom_grassmannianOneIso_hom :
    haveI : Epi (C := Y.Modules) ((QuasicoherentSheaf.pullbackCompιIso g).app F).inv :=
      (inferInstance : Epi ((QuasicoherentSheaf.pullbackCompιIso g).app F).inv)
    Modules.Hom.grassmannianPullbackHom (f := g) (E := F.obj)
          (F := ((QuasicoherentSheaf.pullback g).obj F).obj)
          ((QuasicoherentSheaf.pullbackCompιIso g).app F).inv 1 ≫
        (Modules.grassmannianOneIso F.obj).hom =
      (Modules.grassmannianOneIso ((QuasicoherentSheaf.pullback g).obj F).obj).hom ≫
        projectiveBundle.pullbackHom g F :=
  (Iso.inv_comp_eq _).1 (((Iso.comp_inv_eq _).1
    (projectiveBundlePullbackHom_grassmannianOneIso_inv g F)).trans (Category.assoc _ _ _)).symm

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y T : Scheme.{u}} {g : Y ⟶ X} {F : QuasicoherentSheaf X} {t : T ⟶ Y}
  {Q : FiniteLocallyFreeSheaf T}
  (q : (pullback t).obj ((QuasicoherentSheaf.pullback g).obj F).obj ⟶ Q.obj) [Epi q]
  (q₀ : (pullback (t ≫ g)).obj F.obj ⟶ Q.obj) [Epi q₀]
  (hq : (pullbackComp t g).inv.app F.obj ≫
      (pullback t).map ((QuasicoherentSheaf.pullbackCompιIso g).inv.app F) ≫ q = q₀)
  (hk : ∀ x, Q.rank x = 1)
  (a : T ⟶ projectiveBundle Y ((QuasicoherentSheaf.pullback g).obj F).obj)
  (h : a ≫ (grassmannianOneIso ((QuasicoherentSheaf.pullback g).obj F).obj).inv =
    q.grassmannianClassifyingHom hk)

include hq h in
/-- **`P(g^* F) ⟶ P(F)` on points.** Let `a : T ⟶ P(g^* F)` correspond, under
`P(g^* F) ≅ G(1, g^* F)`, to the point classifying an invertible quotient `q` of `t^* g^* F`. Then
`a` followed by `P(g^* F) ⟶ P(F)` corresponds, under `P(F) ≅ G(1, F)`, to the point classifying
`q₀`, the quotient `q` read as a quotient of `(t ≫ g)^* F ≅ t^* g^* F`. -/
theorem Hom.comp_projectiveBundlePullbackHom_grassmannianOneIso_inv :
    (a ≫ projectiveBundle.pullbackHom g F) ≫ (grassmannianOneIso F.obj).inv =
      q₀.grassmannianClassifyingHom hk := by
  have : Epi (C := Y.Modules) ((QuasicoherentSheaf.pullbackCompιIso g).app F).inv :=
    (inferInstance : Epi ((QuasicoherentSheaf.pullbackCompιIso g).app F).inv)
  subst hq
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (a ≫ ·)
    (Scheme.Hom.projectiveBundlePullbackHom_grassmannianOneIso_inv g F)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) h).trans ?_
  exact Hom.grassmannianClassifyingHom_grassmannianPullbackHom _ _ _

/-- **The comparison of `𝒪(1)` with the classified quotient commutes with base change.** In the
situation of `Hom.comp_projectiveBundlePullbackHom_grassmannianOneIso_inv`, the identification
of `(a ≫ (P(g^* F) ⟶ P(F)))^* 𝒪(1)` with the target of `q₀` is the identification of `a^* 𝒪(1)`
with the target of `q`, through `(a ≫ (P(g^* F) ⟶ P(F)))^* 𝒪(1) ≅ a^* (P(g^* F) ⟶ P(F))^* 𝒪(1)`
and the comparison of twisting sheaves
`projectiveBundle.pullbackHomTwistingSheafIso g F 1 : (P(g^* F) ⟶ P(F))^* 𝒪(1) ≅ 𝒪(1)`. -/
@[reassoc]
theorem Hom.projectiveBundleTwistIso_comp_projectiveBundlePullbackHom_hom :
    (q₀.projectiveBundleTwistIso hk (a ≫ projectiveBundle.pullbackHom g F)
        (q.comp_projectiveBundlePullbackHom_grassmannianOneIso_inv q₀ hq hk a h)).hom =
      (pullbackComp a (projectiveBundle.pullbackHom g F)).inv.app _ ≫
        (pullback a).map (projectiveBundle.pullbackHomTwistingSheafHom g F 1) ≫
          (q.projectiveBundleTwistIso hk a h).hom := by
  have ha := q.comp_projection_of_comp_grassmannianOneIso_inv hk a h
  -- Both sides are characterized by their composite with the invertible quotient of
  -- `(t ≫ g)^* F` attached to `a ≫ (P(g^* F) ⟶ P(F))`, which is an epimorphism.
  refine (cancel_epi (projectiveBundle.quotientOfMap ⟨F.obj, inferInstance⟩
    ((q₀.comp_projection_of_comp_grassmannianOneIso_inv hk _
      (q.comp_projectiveBundlePullbackHom_grassmannianOneIso_inv q₀ hq hk a h))))).1 ?_
  refine (Hom.quotientOfMap_projectiveBundleTwistIso_hom _ _ _ _).trans ?_
  refine hq.symm.trans ?_
  refine (congrArg (fun x ↦ _ ≫ _ ≫ x)
    (Hom.quotientOfMap_projectiveBundleTwistIso_hom q hk a h).symm).trans ?_
  exact (projectiveBundle.quotientOfMap_comp_pullbackHom_assoc g F a ha _).symm

end AlgebraicGeometry.Scheme.Modules

