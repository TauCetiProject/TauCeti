/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Map
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.RankOne
import TauCeti.AlgebraicGeometry.Modules.Pullback.Factorization
import TauCeti.AlgebraicGeometry.ProjectiveBundle.TwistingSheaf

/-!
# Classifying maps of invertible quotients

Let `F` be a quasi-coherent module on a scheme `T`. In the quotient convention, a point of the
projective bundle `P(F) = Proj_T (Sym F)` is an invertible quotient. This file constructs, for an
invertible quotient `q : F ⟶ L` (an epimorphism onto an invertible sheaf), the section
`projectiveBundle.sectionOfQuotient L q : T ⟶ P(F)` of the projection: it is the inverse of the
isomorphism `P(L) ≅ T` followed by the closed immersion `P(L) ⟶ P(F)` induced by `q`. Pulling the
tautological quotient `π^* F ⟶ 𝒪(1)` back along this section recovers `q`, up to an identification
of the pulled-back `𝒪(1)` with `L`
(`projectiveBundle.pullback_universalQuotient_sectionOfQuotient`).

For a morphism `f : T ⟶ S` and a quasi-coherent module `E` on `S`, an invertible quotient
`q : f^* E ⟶ L` gives the morphism `projectiveBundle.classifyingMap f E L q : T ⟶ P(E)` over `f`,
the section of `P(f^* E)` attached to `q` followed by the base change `P(f^* E) ⟶ P(E)`.

The key input is that the closed immersion `P(G) ⟶ P(F)` induced by an epimorphism `q : F ⟶ G`
pulls the tautological quotient of `P(F)` back to the tautological quotient of `P(G)` precomposed
with `q` (`projectiveBundle.mapOfEpi_pullback_universalQuotient`, in
`TauCeti.AlgebraicGeometry.ProjectiveBundle.Map`).

## Main definitions

* `TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.sectionOfQuotient`: the section of
  `P(F) ⟶ T` attached to an invertible quotient of `F`.
* `TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.sectionOfQuotientTwistIso`: the
  identification of the pullback of `𝒪(1)` along this section with the quotient line bundle.
* `TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.classifyingMap`: the morphism to
  `P(E)` over `f` attached to an invertible quotient of `f^* E`.

## Main results

* `projectiveBundle.pullback_universalQuotient_sectionOfQuotient`: the section attached to `q`
  pulls the tautological quotient back to `q`.
* `projectiveBundle.classifyingMap_projection`: the morphism attached to an invertible quotient of
  `f^* E` lies over `f`.

## References

* [The Stacks Project, Section 27.21, Projective bundles](https://stacks.math.columbia.edu/tag/01OA)
* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique II*, §4.2.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

open _root_.AlgebraicGeometry Scheme.Modules

section SectionOfQuotient

variable {T : Scheme.{u}} {F : QuasicoherentSheaf T} (L : InvertibleSheaf T) (q : F.obj ⟶ L.obj)
  [Epi q]

/-- The section of `P(F) ⟶ T` attached to an invertible quotient `q : F ⟶ L`: the inverse of the
isomorphism `P(L) ≅ T`, followed by the closed immersion `P(L) ⟶ P(F)` induced by `q`. -/
def sectionOfQuotient : T ⟶ projectiveBundle T F.obj :=
  (rankOne L).inv ≫ mapOfEpi (G := ⟨L.obj, inferInstance⟩) q

/-- The section attached to `q` is the inverse of the rank-one comparison followed by the closed
immersion `P(L) ⟶ P(F)` induced by `q`. -/
theorem sectionOfQuotient_def :
    sectionOfQuotient L q = (rankOne L).inv ≫ mapOfEpi (G := ⟨L.obj, inferInstance⟩) q :=
  (rfl)

/-- The morphism attached to an invertible quotient of `F` is a section of the projection of
`P(F)`. -/
@[reassoc (attr := simp)]
theorem sectionOfQuotient_projection :
    sectionOfQuotient L q ≫ projection T F.obj = 𝟙 T := by
  rw [sectionOfQuotient, Category.assoc, mapOfEpi_projection, rankOne_inv_projection]

/-- The identification of the pullback of `𝒪(1)` along the section attached to `q` with `L`. After
writing the section as `(rankOne L).inv ≫ mapOfEpi q`, it is the pullback along `(rankOne L).inv`
of the twist comparison `(mapOfEpi q)^* 𝒪(1) ≅ 𝒪_{P(L)}(1)` followed by the inverse of the
tautological quotient `π^* L ≅ 𝒪(1)` of `P(L)`, and then the identification
`(π^{-1})^* π^* L ≅ L`. -/
def sectionOfQuotientTwistIso :
    (pullback (sectionOfQuotient L q)).obj (twistingSheaf T F.obj 1).obj ≅ L.obj :=
  pullbackObjIsoOfEqComp (sectionOfQuotient_def L q)
    (mapOfEpiTwistingSheafIso (G := ⟨L.obj, inferInstance⟩) q 1 ≪≫
      (asIso (universalQuotient T L.obj)).symm)
    ((pullbackCompIsoId (rankOne_inv_projection L)).app L.obj)

/-- Pullback along a quotient section identifies every twist with the corresponding
power of the quotient line bundle in the Picard group. -/
@[simp]
theorem pullback_sectionOfQuotient_twistingSheaf (m : ℤ) :
    LineBundleClass.mk ((InvertibleSheaf.pullback (sectionOfQuotient L q)).obj
      (twistingSheaf T F.obj m)) = LineBundleClass.mk L ^ m := by
  rw [← LineBundleClass.pullback_mk,
    lineBundleClass_twistingSheaf_eq_zpow T F.obj m,
    LineBundleClass.pullback_zpow, LineBundleClass.pullback_mk]
  congr 1
  rw [LineBundleClass.mk_eq_mk_iff]
  exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫ sectionOfQuotientTwistIso L q⟩

/-- The identification `sectionOfQuotientTwistIso` as a composite. -/
theorem sectionOfQuotientTwistIso_hom :
    (sectionOfQuotientTwistIso L q).hom =
      (mapOfEpiTwistingSheafHom (G := ⟨L.obj, inferInstance⟩) q 1 ≫
          inv (universalQuotient T L.obj)).pullbackOfEq (sectionOfQuotient_def L q).symm ≫
        (pullbackCompIsoId (rankOne_inv_projection L)).hom.app L.obj := by
  simp [sectionOfQuotientTwistIso, pullbackObjIsoOfEqComp_hom]

/-- **The section attached to an invertible quotient classifies it.** Pulling back the tautological
quotient `π^* F ⟶ 𝒪(1)` along the section of `P(F)` attached to `q : F ⟶ L` gives `q`, up to the
identification `sectionOfQuotientTwistIso` of the pulled-back `𝒪(1)` with `L` and the isomorphism
`(𝟙 T)^* F ≅ F`. -/
theorem pullback_universalQuotient_sectionOfQuotient :
    (universalQuotient T F.obj).pullbackOfEq (sectionOfQuotient_projection L q) ≫
        (sectionOfQuotientTwistIso L q).hom =
      (pullbackId T).hom.app F.obj ≫ q := by
  have hq : (universalQuotient T F.obj).pullbackOfEq
        (mapOfEpi_projection (G := ⟨L.obj, inferInstance⟩) q) ≫
      mapOfEpiTwistingSheafHom (G := ⟨L.obj, inferInstance⟩) q 1 ≫
        inv (universalQuotient T L.obj) = (pullback (projection T L.obj)).map q := by
    rw [← Category.assoc, IsIso.comp_inv_eq]
    exact mapOfEpi_pullback_universalQuotient (G := ⟨L.obj, inferInstance⟩) q
  have hr := rankOne_inv_projection L
  rw [sectionOfQuotientTwistIso_hom]
  -- `refine` replaces `rw`, which does not match the composition law here: `F.obj` is in
  -- `SheafOfModules`, which is `Scheme.Modules` only by unfolding.
  refine (Hom.pullbackOfEq_pullbackOfEq_comp_assoc
    (mapOfEpi_projection (G := ⟨L.obj, inferInstance⟩) q) hr (sectionOfQuotient_def L q).symm
    (universalQuotient T F.obj)
    (mapOfEpiTwistingSheafHom (G := ⟨L.obj, inferInstance⟩) q 1 ≫ inv (universalQuotient T L.obj))
    ((pullbackCompIsoId hr).hom.app L.obj)).symm.trans ?_
  rw [hq, pullbackCompIsoId_hom_app]
  refine (Hom.pullbackOfEq_pullback_map_assoc hr q _).trans ?_
  -- `naturality` ends in `(𝟭 _).map q`, which is `q`. `rw` does not match `Functor.id_map` here.
  exact (pullbackId T).hom.naturality q

/-- The section attached to the identity of an invertible sheaf is the inverse of the rank-one
comparison `P(L) ≅ T`. -/
@[simp]
theorem sectionOfQuotient_id :
    sectionOfQuotient (F := ⟨L.obj, inferInstance⟩) L (𝟙 _) = (rankOne L).inv := by
  rw [sectionOfQuotient_def, mapOfEpi_id, Category.comp_id]

end SectionOfQuotient

section ClassifyingMap

variable {S T : Scheme.{u}} (f : T ⟶ S) (E : QuasicoherentSheaf S) (L : InvertibleSheaf T)
  (q : ((QuasicoherentSheaf.pullback f).obj E).obj ⟶ L.obj) [Epi q]

/-- The morphism `T ⟶ P(E)` over `f : T ⟶ S` attached to an invertible quotient `q : f^* E ⟶ L`:
the section of `P(f^* E) ⟶ T` attached to `q`, followed by the base change morphism
`P(f^* E) ⟶ P(E)`. -/
def classifyingMap : T ⟶ projectiveBundle S E.obj :=
  sectionOfQuotient L q ≫ pullbackHom f E

/-- The morphism attached to `q` is the section of `P(f^* E)` attached to `q` followed by the base
change morphism. -/
theorem classifyingMap_def : classifyingMap f E L q = sectionOfQuotient L q ≫ pullbackHom f E :=
  (rfl)

/-- The morphism attached to an invertible quotient of `f^* E` lies over `f`. -/
@[reassoc (attr := simp)]
theorem classifyingMap_projection : classifyingMap f E L q ≫ projection S E.obj = f := by
  rw [classifyingMap, Category.assoc, pullbackHom_projection, sectionOfQuotient_projection_assoc]

end ClassifyingMap

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
