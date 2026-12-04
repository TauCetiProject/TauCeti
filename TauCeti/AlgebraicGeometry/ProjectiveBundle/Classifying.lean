/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Map
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.RankOne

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
with `q` (`projectiveBundle.mapOfEpi_pullback_universalQuotient`). It is checked on the affine
charts, where the twisting sheaves are those of the projective spectra of graded rings and the
tautological quotients send a section `e` to the fraction `e / 1`; for a morphism of graded algebras
`φ`, the comparison of twisting sheaves sends `e / 1` to `φ e / 1`
(`CommMon.relativeProjTwistingSheafMap_app_pullbackSections_relativeProjToTwistingSheaf`).

## Main definitions

* `TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.sectionOfQuotient`: the section of
  `P(F) ⟶ T` attached to an invertible quotient of `F`.
* `TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.sectionOfQuotientTwistIso`: the
  identification of the pullback of `𝒪(1)` along this section with the quotient line bundle.
* `TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.classifyingMap`: the morphism to
  `P(E)` over `f` attached to an invertible quotient of `f^* E`.

## Main results

* `projectiveBundle.mapOfEpi_pullback_universalQuotient`: compatibility of `mapOfEpi` with the
  tautological quotients.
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

section MapOfEpi

variable {S : Scheme.{u}} {F G : QuasicoherentSheaf S} (q : F.obj ⟶ G.obj) [Epi q]

/-- The comparison of twists along `mapOfEpi` is the comparison of twisting sheaves of the
induced morphism of relative `Proj`s. -/
private theorem mapOfEpiTwistingSheafHom_one_eq :
    mapOfEpiTwistingSheafHom q 1 =
      eqToHom (congrArg (fun g ↦ (pullback g).obj (twistingSheaf S F.obj 1).obj) (mapOfEpi_def q)) ≫
      CommMon.relativeProjTwistingSheafMap ((gradedSymmetricAlgebra S).map
        (ObjectProperty.homMk q)).hom (irrelevant_le_map_of_epi q) 1 := by
  have h := mapOfEpiTwistingSheafHom_def q 1
  have hF : eqToHom (twistingSheaf_obj S F.obj 1) = 𝟙 (twistingSheaf S F.obj 1).obj :=
    eqToHom_refl _ _
  have hG : eqToHom (twistingSheaf_obj S G.obj 1) = 𝟙 (twistingSheaf S G.obj 1).obj :=
    eqToHom_refl _ _
  rw [hF, hG] at h
  simp only [pullbackCongr, eqToIso.hom, eqToHom_app] at h
  -- `h` mixes the category instances of `S.Modules` and `SheafOfModules S.ringCatSheaf`, which
  -- agree only up to unfolding, so the identity laws need `erw`
  erw [Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact h

/-- The comparison of twists along `mapOfEpi` sends the pullback of the section `e / 1` of `𝒪(1)`
attached to a section `e` of `F` over an affine open to the section `q e / 1`. -/
private theorem relativeProjTwistingSheafMap_app_pullbackSections_xOne (U : S.Opens)
    (hU : IsAffineOpen U) (s : Γ(F.obj, U)) :
    (CommMon.relativeProjTwistingSheafMap ((gradedSymmetricAlgebra S).map
        (ObjectProperty.homMk q)).hom (irrelevant_le_map_of_epi q) 1).app
        (CommMon.relativeProjMap ((gradedSymmetricAlgebra S).map (ObjectProperty.homMk q)).hom
          (irrelevant_le_map_of_epi q) ⁻¹ᵁ projection S F.obj ⁻¹ᵁ U)
        ((CommMon.relativeProjMap ((gradedSymmetricAlgebra S).map (ObjectProperty.homMk q)).hom
          (irrelevant_le_map_of_epi q)).pullbackSections (twistingSheaf S F.obj 1).obj
          (projection S F.obj ⁻¹ᵁ U)
          ((((gradedSymmetricAlgebra S).obj ⟨F.obj, inferInstance⟩).obj.relativeProjToTwistingSheaf
            Nat.cast_one).app U
            ((gradedSymmetricAlgebraXOneIso ⟨F.obj, inferInstance⟩).inv.app U s))) =
      (((gradedSymmetricAlgebra S).obj G).obj.relativeProjTwistingSheaf 1).presheaf.map
        (homOfLE (CommMon.preimage_relativeProjToBase
          ((gradedSymmetricAlgebra S).map (ObjectProperty.homMk q)).hom
          (irrelevant_le_map_of_epi q) U).le).op
        ((((gradedSymmetricAlgebra S).obj G).obj.relativeProjToTwistingSheaf Nat.cast_one).app U
          ((gradedSymmetricAlgebraXOneIso G).inv.app U (Scheme.Modules.Hom.app q U s))) := by
  refine (CommMon.relativeProjTwistingSheafMap_app_pullbackSections_relativeProjToTwistingSheaf
    ((gradedSymmetricAlgebra S).map (ObjectProperty.homMk q)).hom (irrelevant_le_map_of_epi q) 1
    Nat.cast_one ⟨U, hU⟩ _).trans ?_
  congr 2
  exact congrArg (fun f ↦ f.app U s)
    (gradedSymmetricAlgebraXOneIso_inv_naturality (ObjectProperty.homMk q))

/-- **The closed immersion `P(G) ⟶ P(F)` induced by an epimorphism `q : F ⟶ G` pulls the
tautological quotient back to the tautological quotient precomposed with `q`.** Through the
identifications of pullbacks along `P(G) ⟶ P(F) ⟶ S` and `P(G) ⟶ S`, the pullback of
`π^* F ⟶ 𝒪(1)` followed by the comparison of twists `mapOfEpiTwistingSheafHom q 1` is
`π^* q : π^* F ⟶ π^* G` followed by the tautological quotient of `P(G)`. -/
theorem mapOfEpi_pullback_universalQuotient :
    (pullbackComp (mapOfEpi q) (projection S F.obj)).inv.app F.obj ≫
        (pullback (mapOfEpi q)).map (universalQuotient S F.obj) ≫ mapOfEpiTwistingSheafHom q 1 =
      (pullbackCongr (mapOfEpi_projection q)).hom.app F.obj ≫
        (pullback (projection S G.obj)).map q ≫ universalQuotient S G.obj := by
  refine pullback_hom_ext_of_isAffineOpen fun U hU s ↦ ?_
  refine (pullbackComp_inv_comp_app_pullbackSections (mapOfEpi q) (projection S F.obj)
    (universalQuotient S F.obj) (mapOfEpiTwistingSheafHom q 1) U s).trans ?_
  refine (congrArg (fun t ↦ (mapOfEpiTwistingSheafHom q 1).app _
    ((mapOfEpi q).pullbackSections (twistingSheaf S F.obj 1).obj (projection S F.obj ⁻¹ᵁ U) t))
    (universalQuotient_app_pullbackSections S F.obj U s)).trans ?_
  rw [mapOfEpiTwistingSheafHom_one_eq]
  refine (eqToHom_comp_app_pullbackSections (mapOfEpi_def q) (twistingSheaf S F.obj 1).obj
    (CommMon.relativeProjTwistingSheafMap ((gradedSymmetricAlgebra S).map
      (ObjectProperty.homMk q)).hom (irrelevant_le_map_of_epi q) 1) _ _).trans ?_
  have hV : mapOfEpi q ⁻¹ᵁ projection S F.obj ⁻¹ᵁ U =
      CommMon.relativeProjMap ((gradedSymmetricAlgebra S).map (ObjectProperty.homMk q)).hom
        (irrelevant_le_map_of_epi q) ⁻¹ᵁ projection S F.obj ⁻¹ᵁ U :=
    congrArg (· ⁻¹ᵁ projection S F.obj ⁻¹ᵁ U) (mapOfEpi_def q)
  refine (congrArg (fun x ↦ (((gradedSymmetricAlgebra S).obj G).obj.relativeProjTwistingSheaf
    1).presheaf.map (eqToHom hV).op x)
    (relativeProjTwistingSheafMap_app_pullbackSections_xOne q U hU s)).trans ?_
  refine Eq.trans ?_ ((pullbackCongr_comp_app_pullbackSections (mapOfEpi_projection q) q
    (universalQuotient S G.obj) U s).trans
    (congrArg _ (universalQuotient_app_pullbackSections S G.obj U
      (Scheme.Modules.Hom.app q U s)))).symm
  exact (Functor.map_comp_apply _ _ _ _).symm

end MapOfEpi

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
  (pullbackCongr (sectionOfQuotient_def L q)).app _ ≪≫
  (pullbackComp (rankOne L).inv (mapOfEpi (G := ⟨L.obj, inferInstance⟩) q)).symm.app _ ≪≫
    (pullback (rankOne L).inv).mapIso
      (mapOfEpiTwistingSheafIso (G := ⟨L.obj, inferInstance⟩) q 1 ≪≫
        (asIso (universalQuotient T L.obj)).symm) ≪≫
    (pullbackCompIsoId (rankOne_inv_projection L)).app L.obj

/-- The identification `sectionOfQuotientTwistIso` as a composite. -/
theorem sectionOfQuotientTwistIso_hom :
    (sectionOfQuotientTwistIso L q).hom =
      (pullbackCongr (sectionOfQuotient_def L q)).hom.app _ ≫
      (pullbackComp (rankOne L).inv (mapOfEpi (G := ⟨L.obj, inferInstance⟩) q)).inv.app _ ≫
        (pullback (rankOne L).inv).map (mapOfEpiTwistingSheafHom (G := ⟨L.obj, inferInstance⟩) q 1 ≫
          inv (universalQuotient T L.obj)) ≫
        (pullbackCompIsoId (rankOne_inv_projection L)).hom.app L.obj := by
  simp [sectionOfQuotientTwistIso]

/-- **The section attached to an invertible quotient classifies it.** Pulling back the tautological
quotient `π^* F ⟶ 𝒪(1)` along the section of `P(F)` attached to `q : F ⟶ L` gives `q`, up to the
identification `sectionOfQuotientTwistIso` of the pulled-back `𝒪(1)` with `L`. -/
theorem pullback_universalQuotient_sectionOfQuotient :
    (pullbackCompIsoId (sectionOfQuotient_projection L q)).inv.app F.obj ≫
        (pullback (sectionOfQuotient L q)).map (universalQuotient T F.obj) ≫
          (sectionOfQuotientTwistIso L q).hom = q := by
  have hM : (pullbackComp (mapOfEpi (G := ⟨L.obj, inferInstance⟩) q)
      (projection T F.obj)).inv.app F.obj ≫
      (pullback (mapOfEpi (G := ⟨L.obj, inferInstance⟩) q)).map (universalQuotient T F.obj) ≫
        mapOfEpiTwistingSheafHom (G := ⟨L.obj, inferInstance⟩) q 1 =
      (pullbackCongr (mapOfEpi_projection (G := ⟨L.obj, inferInstance⟩) q)).hom.app F.obj ≫
        (pullback (projection T L.obj)).map q ≫ universalQuotient T L.obj :=
    mapOfEpi_pullback_universalQuotient (G := ⟨L.obj, inferInstance⟩) q
  have h0 : (pullback (sectionOfQuotient L q)).map (universalQuotient T F.obj) ≫
      (pullbackCongr (sectionOfQuotient_def L q)).hom.app (twistingSheaf T F.obj 1).obj =
      (pullbackCongr (sectionOfQuotient_def L q)).hom.app
          ((pullback (projection T F.obj)).obj F.obj) ≫
        (pullback ((rankOne L).inv ≫ mapOfEpi (G := ⟨L.obj, inferInstance⟩) q)).map
          (universalQuotient T F.obj) :=
    (pullbackCongr _).hom.naturality _
  have hs : ((rankOne L).inv ≫ mapOfEpi (G := ⟨L.obj, inferInstance⟩) q) ≫ projection T F.obj =
      𝟙 T := by
    rw [← sectionOfQuotient_def, sectionOfQuotient_projection]
  rw [sectionOfQuotientTwistIso_hom, reassoc_of% h0,
    reassoc_of% (pullbackCompIsoId_inv_app_pullbackCongr_hom_app (sectionOfQuotient_def L q)
      (sectionOfQuotient_projection L q) hs F.obj)]
  exact pullbackCompIsoId_inv_app_comp_pullback_map_eq
    (mapOfEpi_projection (G := ⟨L.obj, inferInstance⟩) q)
    (rankOne_inv_projection L) hs q (universalQuotient T F.obj)
    (mapOfEpiTwistingSheafHom (G := ⟨L.obj, inferInstance⟩) q 1) (universalQuotient T L.obj) hM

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
