/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Classifying
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.QuotientOfMap.Basic

/-!
# Invertible quotients pulled back from a projective bundle

For a map to `P(E)` over a morphism `f`, the pullback of the tautological quotient
is an invertible quotient of `f^* E`. The classifying map of a given quotient
recovers that quotient with its map from `f^* E`.

## References

* [The Stacks Project, Section 27.21, Projective bundles](https://stacks.math.columbia.edu/tag/01OA)
-/

public section

noncomputable section

open CategoryTheory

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

end ClassifyingMap

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
