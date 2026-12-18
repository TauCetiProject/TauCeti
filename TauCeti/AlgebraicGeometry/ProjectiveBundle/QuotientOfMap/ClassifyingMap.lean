/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Classifying
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.QuotientOfMap.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.TautologicalLine
public import TauCeti.AlgebraicGeometry.VectorBundle.Quasicoherent

/-!
# Invertible quotients pulled back from a projective bundle

For a map to `P(E)` over a morphism `f`, the pullback of the tautological quotient
is an invertible quotient of `f^* E`. The classifying map of a given quotient
recovers that quotient with its map from `f^* E`.

## Main results

* `projectiveBundle.pullback_universalQuotient_classifyingMap`: the universal quotient recovers the
  given quotient after pullback and the canonical comparison with base change.
* `projectiveBundle.pullback_tautologicalLineInclusion_classifyingMap`: the corresponding equation
  for the dual quotient and the tautological line inclusion.

## References

* [The Stacks Project, Section 27.21, Projective bundles](https://stacks.math.columbia.edu/tag/01OA)
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed

universe u

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

open _root_.AlgebraicGeometry Scheme.Modules

variable {S T : Scheme.{u}} {f : T ⟶ S} (E : QuasicoherentSheaf S)

section ClassifyingMap

variable (f) (L : InvertibleSheaf T)
  (q : ((QuasicoherentSheaf.pullback f).obj E).obj ⟶ L.obj) [Epi q]

/-- The pullback of `𝒪(1)` along the classifying map of `q : f^* E ⟶ L` is isomorphic to `L`. -/
def classifyingMapTwistIso :
    (pullback (classifyingMap f E L q)).obj (twistingSheaf S E.obj 1).obj ≅ L.obj :=
  (pullbackCongr (classifyingMap_def f E L q)).app _ ≪≫
  (pullbackComp (sectionOfQuotient L q) (pullbackHom f E)).symm.app _ ≪≫
    (pullback (sectionOfQuotient L q)).mapIso (pullbackHomTwistingSheafIso f E 1) ≪≫
    sectionOfQuotientTwistIso L q

/-- The classifying-map comparison first identifies the composite pullback, then applies
the twist comparisons for base change and for the quotient section. -/
theorem classifyingMapTwistIso_hom :
    (classifyingMapTwistIso f E L q).hom =
      (pullbackCongr (classifyingMap_def f E L q)).hom.app _ ≫
        (pullbackComp (sectionOfQuotient L q) (pullbackHom f E)).inv.app _ ≫
        (pullback (sectionOfQuotient L q)).map (pullbackHomTwistingSheafIso f E 1).hom ≫
        (sectionOfQuotientTwistIso L q).hom :=
  (rfl)

private theorem quotientOfMap_comp_classifyingMapTwistIso :
    let hf := sectionOfQuotient_projection_assoc L q f
    let hc := (Category.assoc (sectionOfQuotient L q) (pullbackHom f E)
      (projection S E.obj)).trans
        (congrArg (sectionOfQuotient L q ≫ ·) (pullbackHom_projection f E))
    quotientOfMap E (classifyingMap_projection f E L q) ≫
      (classifyingMapTwistIso f E L q).hom =
    (pullbackCongr hf).inv.app E.obj ≫ quotientOfMap E hc ≫
      (pullbackComp (sectionOfQuotient L q) (pullbackHom f E)).inv.app
        (twistingSheaf S E.obj 1).obj ≫
      (pullback (sectionOfQuotient L q)).map (pullbackHomTwistingSheafHom f E 1) ≫
      (sectionOfQuotientTwistIso L q).hom := by
  intro hf hc
  rw [classifyingMapTwistIso_hom, pullbackHomTwistingSheafIso_hom]
  rw [quotientOfMap_congr_assoc E (classifyingMap_def f E L q)
    (classifyingMap_projection f E L q) hc]

/-- Pulling back the tautological quotient along the classifying map recovers the
original invertible quotient. -/
theorem quotientOfMap_classifyingMap :
    quotientOfMap E (classifyingMap_projection f E L q) ≫
      (classifyingMapTwistIso f E L q).hom =
    (QuasicoherentSheaf.pullbackCompιIso f).inv.app E ≫ q := by
  -- Factor the classifying map through the base change, then restrict along the quotient section.
  let a := sectionOfQuotient L q
  let b := pullbackHom f E
  let t := projection T ((QuasicoherentSheaf.pullback f).obj E).obj
  let φ := (QuasicoherentSheaf.pullbackCompιIso f).inv.app E
  have hb : b ≫ projection S E.obj = t ≫ f := pullbackHom_projection f E
  have ha : a ≫ t = 𝟙 T := sectionOfQuotient_projection L q
  have hc : (a ≫ b) ≫ projection S E.obj = a ≫ t ≫ f := by rw [Category.assoc, hb]
  have hbase : quotientOfMap E hb ≫ pullbackHomTwistingSheafHom f E 1 =
      (pullbackComp t f).inv.app E.obj ≫ (pullback t).map φ ≫
        universalQuotient T ((QuasicoherentSheaf.pullback f).obj E).obj :=
    pullbackHom_pullback_universalQuotient f E
  have hφ : φ ≫ (pullbackCompIsoId ha).inv.app ((QuasicoherentSheaf.pullback f).obj E).obj =
      (pullbackCompIsoId ha).inv.app ((pullback f).obj E.obj) ≫
        (pullback a).map ((pullback t).map φ) :=
    (pullbackCompIsoId ha).inv.naturality φ
  rw [quotientOfMap_comp_classifyingMapTwistIso f E L q]
  have hcomp : quotientOfMap E hc ≫ (pullbackComp a b).inv.app (twistingSheaf S E.obj 1).obj =
      (pullbackComp a (t ≫ f)).inv.app E.obj ≫ (pullback a).map (quotientOfMap E hb) :=
    quotientOfMap_comp E a hb
  have he : quotientOfMap E hc ≫ (pullbackComp a b).inv.app (twistingSheaf S E.obj 1).obj ≫
      (pullback a).map (pullbackHomTwistingSheafHom f E 1) ≫
      (sectionOfQuotientTwistIso L q).hom =
      (pullbackComp a (t ≫ f)).inv.app E.obj ≫
        (pullback a).map (quotientOfMap E hb ≫ pullbackHomTwistingSheafHom f E 1) ≫
        (sectionOfQuotientTwistIso L q).hom := by
    rw [reassoc_of% hcomp, Functor.map_comp_assoc]
  rw [he, hbase]
  simp only [Functor.map_comp, Category.assoc]
  rw [pullbackCongr_inv_app_comp_pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc
    ha E.obj]
  calc
    _ = φ ≫ (pullbackCompIsoId ha).inv.app _ ≫
        (pullback a).map (universalQuotient T ((QuasicoherentSheaf.pullback f).obj E).obj) ≫
        (sectionOfQuotientTwistIso L q).hom := (reassoc_of% hφ.symm) _
    _ = _ := congrArg (φ ≫ ·) (pullback_universalQuotient_sectionOfQuotient L q)

/-- Under the canonical source and twist identifications, the tautological quotient pulls
back to the chosen quotient. -/
theorem pullback_universalQuotient_classifyingMap :
    (pullback (classifyingMap f E L q)).map (universalQuotient S E.obj) ≫
        (classifyingMapTwistIso f E L q).hom =
      ((pullbackComp (classifyingMap f E L q) (projection S E.obj)).app E.obj ≪≫
        (pullbackCongr (classifyingMap_projection f E L q)).app E.obj).hom ≫
        eqToHom (QuasicoherentSheaf.pullback_obj_obj f E).symm ≫ q := by
  have h := quotientOfMap_classifyingMap f E L q
  rw [quotientOfMap_def, QuasicoherentSheaf.pullbackCompιIso_inv_app] at h
  simp only [Category.assoc] at h
  rw [Iso.trans_hom, Category.assoc]
  exact (Iso.inv_comp_eq
      ((pullbackComp (classifyingMap f E L q) (projection S E.obj)).app E.obj)).mp
    ((Iso.inv_comp_eq ((pullbackCongr (classifyingMap_projection f E L q)).app E.obj)).mp h)

end ClassifyingMap

section DualClassifyingMap

open FiniteLocallyFreeSheaf

variable (F : FiniteLocallyFreeSheaf S) (b : T ⟶ S) (N : InvertibleSheaf T)
  (a : ((QuasicoherentSheaf.pullback b).obj ((toQuasicoherent S).obj F)).obj ⟶ N.obj) [Epi a]

local notation "P" => projectiveBundle S F.obj
local notation "π" => projection S F.obj
local notation "𝒯" => twistingSheaf S F.obj 1
local notation "Fqc" => Functor.obj (toQuasicoherent S) F
local notation "g" => classifyingMap b (Functor.obj (toQuasicoherent S) F) N a
local notation "G" => Scheme.Modules.pullback
  (classifyingMap b (Functor.obj (toQuasicoherent S) F) N a)
local notation "Gπ" => Scheme.Modules.pullback π

local notation "s" => Iso.trans (Iso.app (Scheme.Modules.pullbackComp g π) F.obj)
  (Iso.app (Scheme.Modules.pullbackCongr (classifyingMap_projection b Fqc N a)) F.obj)
local notation "t" => classifyingMapTwistIso b (Functor.obj (toQuasicoherent S) F) N a

/-- The inverse tautological line pulled back along the classifying map identifies with
the internal dual of the chosen quotient line. -/
def classifyingMapDualTwistIso :
    (G).obj (𝒯).dual.obj ≅ (ihom N.obj).obj (𝟙_ T.Modules) :=
  (G).mapIso (eqToIso (C := (P).Modules) (𝒯).dual_obj) ≪≫
    @asIso T.Modules _ _ _ (Scheme.Hom.pullbackInternalDualComparison g (𝒯).obj)
      (InvertibleSheaf.isIso_pullbackInternalDualComparison g (𝒯)) ≪≫
    SheafOfModules.dualIso (R := T.sheaf) (t)

/-- The pulled-back target of the tautological inclusion is the internal dual of the ambient
bundle pulled back along the test map. -/
def classifyingMapDualSourceIso :
    (G).obj ((Scheme.Modules.pullback π).obj (dual F).obj) ≅
      (ihom ((Scheme.Modules.pullback b).obj F.obj)).obj (𝟙_ T.Modules) :=
  (G).mapIso (eqToIso (congrArg (Gπ).obj (dual_obj F)) ≪≫ pullbackInternalDualIso π F) ≪≫
    asIso (Scheme.Hom.pullbackInternalDualComparison g ((Gπ).obj F.obj)) ≪≫
    SheafOfModules.dualIso (R := T.sheaf) (s)

/-- The classified target comparison pulls back the dual-pullback isomorphism for the projection
along the classifying map. It then applies the internal dual comparison along the classifying
map and precomposes with the inverse source identification. -/
@[reassoc]
theorem classifyingMapDualSourceIso_hom :
    (classifyingMapDualSourceIso F b N a).hom =
      (G).map (eqToHom (congrArg (Gπ).obj (dual_obj F)) ≫ (pullbackInternalDualIso π F).hom) ≫
        Scheme.Hom.pullbackInternalDualComparison g
          ((Scheme.Modules.pullback π).obj F.obj) ≫ (pre (s).inv).app (𝟙_ T.Modules) := by
  simp only [classifyingMapDualSourceIso, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
  -- The inner composition mixes `Scheme.Modules` and `SheafOfModules`, so `simp` does not
  -- match its component formulas at reducible transparency.
  congr 1
  exact (Iso.trans_hom _ _).trans (congrArg₂ (fun x y ↦ x ≫ y)
    (asIso_hom _) (SheafOfModules.dualIso_hom (R := T.sheaf) (s)))

/-- The twist comparison pulls back internal duals and then precomposes with the inverse
twist identification. -/
@[reassoc]
theorem classifyingMapDualTwistIso_hom :
    (classifyingMapDualTwistIso F b N a).hom =
      (G).map (eqToHom (C := (P).Modules) (𝒯).dual_obj) ≫
        Scheme.Hom.pullbackInternalDualComparison g (𝒯).obj ≫
          (pre (t).inv).app (𝟙_ T.Modules) := by
  simp only [classifyingMapDualTwistIso, Iso.trans_hom]
  -- `SheafOfModules.dualIso_hom` is stated in the sheaf category rather than in `T.Modules`.
  congr 1
  exact (Iso.trans_hom _ _).trans (congrArg
    (Scheme.Hom.pullbackInternalDualComparison g (𝒯).obj ≫ ·)
    (SheafOfModules.dualIso_hom (R := T.sheaf) (t)))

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
  have hinc := congrArg (fun k ↦ (G).map k)
    (tautologicalLineInclusion_comp_pullbackInternalDualIso_hom F)
  rw [classifyingMapDualSourceIso_hom, classifyingMapDualTwistIso_hom_assoc]
  rw [← Functor.map_comp_assoc]
  refine (congrArg (fun k ↦ k ≫ _ ≫ _) hinc).trans ?_
  let d : (𝒯).dual.obj ⟶ (ihom (𝒯).obj).obj (𝟙_ (P).Modules) := eqToHom (𝒯).dual_obj
  let e := (pre (universalQuotient S F.obj)).app (𝟙_ (P).Modules)
  let c := Scheme.Hom.pullbackInternalDualComparison g
  let q := (pre (C := T.Modules)
    (eqToHom (QuasicoherentSheaf.pullback_obj_obj b Fqc).symm ≫ a)).app (𝟙_ T.Modules)
  -- `Functor.map_comp` does not match until the target of the dual transport is typed as an `ihom`.
  change (G).map (d ≫ e) ≫ c ((Gπ).obj F.obj) ≫ (pre (s).inv).app (𝟙_ T.Modules) =
    (G).map d ≫ (c (𝒯).obj ≫ (pre (t).inv).app (𝟙_ T.Modules)) ≫ q
  rw [Functor.map_comp, Category.assoc, Category.assoc (c (𝒯).obj)]
  exact congrArg ((G).map d ≫ ·) hpre

end DualClassifyingMap

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
