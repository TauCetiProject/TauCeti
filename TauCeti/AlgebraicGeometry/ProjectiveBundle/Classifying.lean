/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Map
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.RankOne
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.TautologicalLine
public import TauCeti.AlgebraicGeometry.VectorBundle.Quasicoherent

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
* `projectiveBundle.pullback_universalQuotient_classifyingMap`: the universal quotient recovers the
  given quotient after pullback and the canonical comparison with base change.
* `projectiveBundle.pullback_tautologicalLineInclusion_classifyingMap`: the corresponding equation
  for the dual quotient and the tautological line inclusion.

## References

* [The Stacks Project, Section 27.21, Projective bundles](https://stacks.math.columbia.edu/tag/01OA)
* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique II*, §4.2.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed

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

local notation "s" => sectionOfQuotient L q
local notation "m" => pullbackHom f E
local notation "g" => classifyingMap f E L q
local notation "π" => projection S E.obj

/-- Pullback along the classifying map factors through its base-change and section maps. -/
def classifyingMapPullbackIso : pullback g ≅ pullback m ⋙ pullback s :=
  pullbackCongr (classifyingMap_def f E L q) ≪≫ (pullbackComp s m).symm

/-- The factorization is the transport to the composite followed by pullback composition. -/
@[reassoc]
theorem classifyingMapPullbackIso_hom_app (M : (projectiveBundle S E.obj).Modules) :
    (classifyingMapPullbackIso f E L q).hom.app M =
      (pullbackCongr (classifyingMap_def f E L q)).hom.app M ≫
        (pullbackComp s m).inv.app M :=
  (rfl)

/-- Pullback along the classifying map identifies the tautological twisting sheaf with the
chosen quotient line. -/
def classifyingMapTwistIso :
    (pullback g).obj (twistingSheaf S E.obj 1).obj ≅ L.obj :=
  (classifyingMapPullbackIso f E L q).app _ ≪≫
    (pullback s).mapIso (pullbackHomTwistingSheafIso f E 1) ≪≫
      sectionOfQuotientTwistIso L q

/-- The pullback of the tautological quotient source along the classifying map is the
pullback of the ambient sheaf to the test scheme. -/
def classifyingMapSourceIso :
    (pullback g).obj ((pullback π).obj E.obj) ≅ (pullback f).obj E.obj :=
  let π' := projection T ((QuasicoherentSheaf.pullback f).obj E).obj
  (classifyingMapPullbackIso f E L q).app _ ≪≫
    (pullback s).mapIso ((pullbackCompIsoOfCommSq
      (⟨pullbackHom_projection f E⟩ : CommSq m π' π f)).app E.obj) ≪≫
      (pullbackCompIsoId (sectionOfQuotient_projection L q)).app _

/-- The twist comparison pastes the base-change twist with the section twist. -/
@[simp, reassoc]
theorem classifyingMapTwistIso_hom :
    (classifyingMapTwistIso f E L q).hom =
      (classifyingMapPullbackIso f E L q).hom.app _ ≫
        (pullback s).map (pullbackHomTwistingSheafIso f E 1).hom ≫
        (sectionOfQuotientTwistIso L q).hom := by
  simp only [classifyingMapTwistIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]

/-- The source comparison is the paste of the two pullback comparisons. -/
@[simp, reassoc]
theorem classifyingMapSourceIso_hom :
    let π' := projection T ((QuasicoherentSheaf.pullback f).obj E).obj
    (classifyingMapSourceIso f E L q).hom =
      (classifyingMapPullbackIso f E L q).hom.app _ ≫
        (pullback s).map ((pullbackCompIsoOfCommSq
          (⟨pullbackHom_projection f E⟩ : CommSq m π' π f)).hom.app E.obj) ≫
            (pullbackCompIsoId (sectionOfQuotient_projection L q)).hom.app _ :=
  (rfl)

/-- The source comparison is the canonical pullback comparison along the test map. -/
theorem classifyingMapSourceIso_eq :
    classifyingMapSourceIso f E L q =
      (pullbackComp g π).app E.obj ≪≫
        (pullbackCongr (classifyingMap_projection f E L q)).app E.obj := by
  apply Iso.ext
  exact pullbackCompIsoOfCommSq_section_hom_app (classifyingMap_def f E L q)
    ⟨pullbackHom_projection f E⟩ (sectionOfQuotient_projection L q)
    (classifyingMap_projection f E L q) E.obj

/-- Under the canonical source and twist identifications, the tautological quotient pulls
back to the chosen quotient. -/
theorem pullback_universalQuotient_classifyingMap :
    (pullback g).map (universalQuotient S E.obj) ≫ (classifyingMapTwistIso f E L q).hom =
      (classifyingMapSourceIso f E L q).hom ≫
        eqToHom (QuasicoherentSheaf.pullback_obj_obj f E).symm ≫ q := by
  let π' := projection T ((QuasicoherentSheaf.pullback f).obj E).obj
  have hm : (pullback m).map (universalQuotient S E.obj) ≫
      (pullbackHomTwistingSheafIso f E 1).hom =
      (pullbackCompIsoOfCommSq
          (⟨pullbackHom_projection f E⟩ : CommSq m π' π f)).hom.app E.obj ≫
        (pullback π').map (eqToHom (QuasicoherentSheaf.pullback_obj_obj f E).symm) ≫
        universalQuotient T ((QuasicoherentSheaf.pullback f).obj E).obj := by
    have hc := pullbackCompIsoOfCommSq_hom_app
      (⟨pullbackHom_projection f E⟩ : CommSq m π' π f) E.obj
    have hc' := congrArg (· ≫ (pullback π').map
        (eqToHom (QuasicoherentSheaf.pullback_obj_obj f E).symm) ≫
        universalQuotient T ((QuasicoherentSheaf.pullback f).obj E).obj) hc
    have h := (Iso.inv_comp_eq ((pullbackComp m π).app E.obj)).mp
      (pullbackHom_pullback_universalQuotient f E)
    simp only [Category.assoc] at hc'
    calc
      _ = (pullback m).map (universalQuotient S E.obj) ≫ pullbackHomTwistingSheafHom f E 1 :=
        congrArg (_ ≫ ·) (pullbackHomTwistingSheafIso_hom f E 1)
      _ = _ := h.trans hc'.symm
  have hs : (pullback s).map (universalQuotient T ((QuasicoherentSheaf.pullback f).obj E).obj) ≫
      (sectionOfQuotientTwistIso L q).hom =
      (pullbackCompIsoId (sectionOfQuotient_projection L q)).hom.app
        ((QuasicoherentSheaf.pullback f).obj E).obj ≫ q :=
    (Iso.inv_comp_eq ((pullbackCompIsoId (sectionOfQuotient_projection L q)).app _)).mp
      (pullback_universalQuotient_sectionOfQuotient L q)
  have ha : (pullback s).map ((pullback π').map
          (eqToHom (QuasicoherentSheaf.pullback_obj_obj f E).symm)) ≫
        (pullbackCompIsoId (sectionOfQuotient_projection L q)).hom.app
          ((QuasicoherentSheaf.pullback f).obj E).obj ≫ q =
      (pullbackCompIsoId (sectionOfQuotient_projection L q)).hom.app
        ((pullback f).obj E.obj) ≫
        eqToHom (QuasicoherentSheaf.pullback_obj_obj f E).symm ≫ q := by
    exact (pullbackCompIsoId (sectionOfQuotient_projection L q)).hom.naturality_assoc
      (eqToHom (QuasicoherentSheaf.pullback_obj_obj f E).symm) q
  have hu := (classifyingMapPullbackIso f E L q).hom.naturality (universalQuotient S E.obj)
  simp only [classifyingMapTwistIso_hom, classifyingMapSourceIso_hom, Category.assoc]
  rw [reassoc_of% hu, ← Functor.map_comp_assoc, hm, Functor.map_comp, Functor.map_comp,
    Category.assoc, Category.assoc, hs, ha]

end ClassifyingMap

section DualClassifyingMap

open FiniteLocallyFreeSheaf

variable {S T : Scheme.{u}} (F : FiniteLocallyFreeSheaf S) (b : T ⟶ S) (N : InvertibleSheaf T)
  (a : ((QuasicoherentSheaf.pullback b).obj ((toQuasicoherent S).obj F)).obj ⟶ N.obj) [Epi a]

local notation "P" => projectiveBundle S F.obj
local notation "π" => projection S F.obj
local notation "𝒯" => twistingSheaf S F.obj 1
local notation "Fqc" => Functor.obj (toQuasicoherent S) F
local notation "g" => classifyingMap b (Functor.obj (toQuasicoherent S) F) N a
local notation "G" => Scheme.Modules.pullback
  (classifyingMap b (Functor.obj (toQuasicoherent S) F) N a)

local notation "V" => Functor.obj (InvertibleSheaf.toFiniteLocallyFree P) (twistingSheaf S F.obj 1)
local notation "s" => classifyingMapSourceIso b (Functor.obj (toQuasicoherent S) F) N a
local notation "t" => classifyingMapTwistIso b (Functor.obj (toQuasicoherent S) F) N a

/-- The inverse tautological line pulled back along the classifying map identifies with
the internal dual of the chosen quotient line. -/
def classifyingMapDualTwistIso :
    (G).obj (𝒯).dual.obj ≅ (ihom N.obj).obj (𝟙_ T.Modules) :=
  (G).mapIso (tautologicalLineSourceIso F) ≪≫ pullbackInternalDualIso g V ≪≫
    SheafOfModules.dualIso (R := T.sheaf) (t)

/-- The pulled-back target of the tautological inclusion is the internal dual of the ambient
bundle pulled back along the test map. -/
def classifyingMapDualSourceIso :
    (G).obj ((Scheme.Modules.pullback π).obj (dual F).obj) ≅
      (ihom ((Scheme.Modules.pullback b).obj F.obj)).obj (𝟙_ T.Modules) :=
  (G).mapIso (tautologicalLineTargetIso F).symm ≪≫
    @asIso _ _ _ _ (Scheme.Hom.pullbackInternalDualComparison g
      ((Scheme.Modules.pullback π).obj F.obj))
      (by
        rw [← FiniteLocallyFreeSheaf.pullback_obj_obj π F]
        infer_instance) ≪≫
    SheafOfModules.dualIso (R := T.sheaf) (s)

/-- The classified target comparison uses the inverse tautological comparison, pullback
of the internal dual, and precomposition by the inverse source identification. -/
@[reassoc]
theorem classifyingMapDualSourceIso_hom :
    (classifyingMapDualSourceIso F b N a).hom =
      (G).map (tautologicalLineTargetIso F).inv ≫
        Scheme.Hom.pullbackInternalDualComparison g
          ((Scheme.Modules.pullback π).obj F.obj) ≫ (pre (s).inv).app (𝟙_ T.Modules) := by
  simp only [classifyingMapDualSourceIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  refine congrArg (_ ≫ ·) ((Iso.trans_hom _ _).trans ?_)
  exact congrArg₂ CategoryStruct.comp rfl
    (SheafOfModules.dualIso_hom (R := T.sheaf) (s))

/-- In the classified dual source comparison, the last precomposition is along the
canonical inverse comparison between the iterated pullback and pullback along the test map. -/
theorem classifyingMapDualSourceIso_hom_eq :
    (classifyingMapDualSourceIso F b N a).hom =
      (G).map (tautologicalLineTargetIso F).inv ≫
        Scheme.Hom.pullbackInternalDualComparison g ((Scheme.Modules.pullback π).obj F.obj) ≫
          (pre ((Scheme.Modules.pullbackCongr (classifyingMap_projection b Fqc N a)).inv.app
            F.obj ≫ (Scheme.Modules.pullbackComp g π).inv.app F.obj)).app (𝟙_ T.Modules) := by
  rw [classifyingMapDualSourceIso_hom, classifyingMapSourceIso_eq b Fqc N a]
  simp only [Iso.trans_inv, Iso.app_inv, toQuasicoherent_obj_obj]

/-- The twist comparison pulls back internal duals and then precomposes with the inverse
twist identification. -/
@[reassoc]
theorem classifyingMapDualTwistIso_hom :
    (classifyingMapDualTwistIso F b N a).hom =
      (G).map (tautologicalLineSourceIso F).hom ≫
        Scheme.Hom.pullbackInternalDualComparison g (𝒯).obj ≫
          (pre (t).inv).app (𝟙_ T.Modules) := by
  simp only [classifyingMapDualTwistIso, Iso.trans_hom, Functor.mapIso_hom]
  refine congrArg (_ ≫ ·) ((Iso.trans_hom _ _).trans ?_)
  exact congrArg₂ CategoryStruct.comp (pullbackInternalDualIso_hom g V)
    (SheafOfModules.dualIso_hom (R := T.sheaf) (t))

/-- At the classifying map of an invertible quotient, the tautological inclusion is its dual. -/
theorem pullback_tautologicalLineInclusion_classifyingMap :
    (G).map (tautologicalLineInclusion F) ≫ (classifyingMapDualSourceIso F b N a).hom =
      (classifyingMapDualTwistIso F b N a).hom ≫
        (pre (C := T.Modules)
          (eqToHom (QuasicoherentSheaf.pullback_obj_obj b Fqc).symm ≫ a)).app (𝟙_ T.Modules) := by
  have hq : (G).map (universalQuotient S F.obj) ≫ (t).hom =
      (s).hom ≫ eqToHom (QuasicoherentSheaf.pullback_obj_obj b Fqc).symm ≫ a :=
    pullback_universalQuotient_classifyingMap b Fqc N a
  have hpre := Scheme.Hom.pullback_map_pre_app_comp_pullbackInternalDualComparison
    g (universalQuotient S F.obj) (s) (t)
      (eqToHom (QuasicoherentSheaf.pullback_obj_obj b Fqc).symm ≫ a) hq
  rw [classifyingMapDualSourceIso_hom, classifyingMapDualTwistIso_hom_assoc]
  rw [← Functor.map_comp_assoc, tautologicalLineInclusion_comp_targetIso_inv,
    Functor.map_comp, Category.assoc]
  simpa only [toQuasicoherent_obj_obj, Category.assoc] using
    congrArg ((G).map (tautologicalLineSourceIso F).hom ≫ ·) hpre

end DualClassifyingMap

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
