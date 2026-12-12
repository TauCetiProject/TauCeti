/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Classifying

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

/-- The invertible sheaf pulled back from the tautological twist along a map to `P(E)`. -/
abbrev quotientLine (a : T ⟶ projectiveBundle S E.obj) : InvertibleSheaf T :=
  (InvertibleSheaf.pullback a).obj (twistingSheaf S E.obj 1)

/-- The line of a quotient is the module pullback of the tautological twist. -/
theorem quotientLine_obj (a : T ⟶ projectiveBundle S E.obj) :
    (quotientLine E a).obj = (pullback a).obj (twistingSheaf S E.obj 1).obj :=
  InvertibleSheaf.pullback_obj_obj a (twistingSheaf S E.obj 1)

/-- The invertible quotient of `f^* E` associated to a morphism `a` to `P(E)` over `f`. -/
def quotientOfMap {a : T ⟶ projectiveBundle S E.obj}
    (ha : a ≫ projection S E.obj = f) :
    (pullback f).obj E.obj ⟶ (pullback a).obj (twistingSheaf S E.obj 1).obj :=
  (pullbackCongr ha).inv.app E.obj ≫
    (pullbackComp a (projection S E.obj)).inv.app E.obj ≫
    (pullback a).map (universalQuotient S E.obj)

/-- The quotient is the pullback of the universal quotient after comparing its source
with the pullback of `E` along the base morphism. -/
theorem quotientOfMap_def {a : T ⟶ projectiveBundle S E.obj}
    (ha : a ≫ projection S E.obj = f) :
    quotientOfMap E ha =
      (pullbackCongr ha).inv.app E.obj ≫
        (pullbackComp a (projection S E.obj)).inv.app E.obj ≫
        (pullback a).map (universalQuotient S E.obj) :=
  (rfl)

private theorem pullbackCongr_refl_hom_app {X Y : Scheme.{u}} (g : X ⟶ Y) (M : Y.Modules) :
    (pullbackCongr (rfl : g = g)).hom.app M = 𝟙 ((pullback g).obj M) :=
  (congrArg (fun e ↦ e.hom.app M) (pullbackCongr_refl g)).trans
    (NatTrans.id_app (pullback g) M)

private theorem pullbackCongr_refl_inv_app {X Y : Scheme.{u}} (g : X ⟶ Y) (M : Y.Modules) :
    (pullbackCongr (rfl : g = g)).inv.app M = 𝟙 ((pullback g).obj M) :=
  (congrArg (fun e ↦ e.inv.app M) (pullbackCongr_refl g)).trans
    (NatTrans.id_app (pullback g) M)

private theorem quotientOfMap_rfl (a : T ⟶ projectiveBundle S E.obj) :
    quotientOfMap E (rfl : a ≫ projection S E.obj = a ≫ projection S E.obj) =
      (pullbackComp a (projection S E.obj)).inv.app E.obj ≫
        (pullback a).map (universalQuotient S E.obj) := by
  rw [quotientOfMap_def]
  exact (congrArg (· ≫ _) (pullbackCongr_refl_inv_app (a ≫ projection S E.obj) E.obj)).trans
    (Category.id_comp _)

instance {a : T ⟶ projectiveBundle S E.obj} (ha : a ≫ projection S E.obj = f) :
    Epi (quotientOfMap E ha) := by
  rw [quotientOfMap_def]
  have := Functor.preservesEpimorphisms_of_adjunction (pullbackPushforwardAdjunction a)
  have : Epi (universalQuotient S E.obj) := epi_universalQuotient S E.obj
  have hq : Epi ((pullback a).map (universalQuotient S E.obj)) :=
    (pullback a).map_epi _
  have h₁ : IsIso ((pullbackCongr ha).inv.app E.obj) := ((pullbackCongr ha).app E.obj).isIso_inv
  have h₂ : IsIso ((pullbackComp a (projection S E.obj)).inv.app E.obj) :=
    ((pullbackComp a (projection S E.obj)).app E.obj).isIso_inv
  exact epi_comp' (@IsIso.epi_of_iso _ _ _ _ _ h₁)
    (epi_comp' (@IsIso.epi_of_iso _ _ _ _ _ h₂) hq)

/-- Evaluating the quotient on a pulled-back section gives the pullback of the associated
tautological section. -/
theorem quotientOfMap_app_pullbackSectionsLE {a : T ⟶ projectiveBundle S E.obj}
    (ha : a ≫ projection S E.obj = f) (U : S.Opens) {V : T.Opens} (hV : V ≤ f ⁻¹ᵁ U)
    (s : Γ(E.obj, U)) :
    (quotientOfMap E ha).app V (f.pullbackSectionsLE E.obj U V hV s) =
      a.pullbackSectionsLE _ (projection S E.obj ⁻¹ᵁ U) V
        (by simpa only [← Scheme.Hom.comp_preimage, ha] using hV)
        ((universalQuotient S E.obj).app _
          ((projection S E.obj).pullbackSections E.obj U s)) := by
  subst f
  rw [quotientOfMap_rfl]
  exact (Scheme.Hom.pullbackComp_inv_app_comp_map_app_pullbackSectionsLE
    (projection S E.obj) E.obj U a _ le_rfl (universalQuotient S E.obj) hV s).trans
      (congrArg (fun x ↦ a.pullbackSectionsLE _ _ V _ ((universalQuotient S E.obj).app _ x))
        (Scheme.Hom.pullbackSectionsLE_self (projection S E.obj) E.obj U s))

/-- Precomposing a map to the projective bundle pulls back its invertible quotient. -/
@[reassoc]
theorem quotientOfMap_comp {V : Scheme.{u}} (g : V ⟶ T)
    {a : T ⟶ projectiveBundle S E.obj} (ha : a ≫ projection S E.obj = f) :
    quotientOfMap E (show (g ≫ a) ≫ projection S E.obj = g ≫ f by rw [Category.assoc, ha]) ≫
        (pullbackComp g a).inv.app (twistingSheaf S E.obj 1).obj =
      (pullbackComp g f).inv.app E.obj ≫ (pullback g).map (quotientOfMap E ha) := by
  subst f
  let p := projection S E.obj
  let q := universalQuotient S E.obj
  have hq := (pullbackComp g a).inv.naturality q
  dsimp only [Functor.comp_map] at hq
  rw [quotientOfMap_def]
  -- Read the pullback of the composite over the associated base morphism.
  change (pullbackCongr (Category.assoc g a p)).inv.app E.obj ≫
      ((pullbackComp (g ≫ a) p).inv.app E.obj ≫ (pullback (g ≫ a)).map q) ≫
        (pullbackComp g a).inv.app _ =
      (pullbackComp g (a ≫ p)).inv.app E.obj ≫ (pullback g).map (quotientOfMap E rfl)
  have hassoc :
      (pullbackComp g (a ≫ p)).inv.app E.obj ≫
          (pullback g).map ((pullbackComp a p).inv.app E.obj) =
        (pullbackCongr (Category.assoc g a p)).inv.app E.obj ≫
          (pullbackComp (g ≫ a) p).inv.app E.obj ≫
          (pullbackComp g a).inv.app ((pullback p).obj E.obj) :=
    pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app g a p E.obj
  -- Normalize the quotient over the composite before expanding the outer functor map.
  rw [quotientOfMap_rfl, Functor.map_comp]
  simp only [Category.assoc]
  rw [hq, ← reassoc_of% hassoc]

/-- Transporting either the projective-bundle map or the base morphism commutes with the
construction of the quotient. -/
@[reassoc]
theorem quotientOfMap_congr {g : T ⟶ S}
    {a b : T ⟶ projectiveBundle S E.obj} (hab : a = b) (hfg : g = f)
    (ha : a ≫ projection S E.obj = f) (hb : b ≫ projection S E.obj = g) :
    quotientOfMap E ha ≫ (pullbackCongr hab).hom.app (twistingSheaf S E.obj 1).obj =
      (pullbackCongr hfg).inv.app E.obj ≫ quotientOfMap E hb := by
  subst b f
  simp only [pullbackCongr_refl_hom_app, Category.comp_id]
  exact ((congrArg (· ≫ quotientOfMap E hb) (pullbackCongr_refl_inv_app g E.obj)).trans
    (Category.id_comp _)).symm

section ClassifyingMap

private theorem quotientOfMap_pullbackHom (f : T ⟶ S) :
    let t := projection T ((QuasicoherentSheaf.pullback f).obj E).obj
    quotientOfMap E (pullbackHom_projection f E) ≫ pullbackHomTwistingSheafHom f E 1 =
      (pullbackComp t f).inv.app E.obj ≫
        (pullback t).map ((QuasicoherentSheaf.pullbackCompιIso f).inv.app E) ≫
        universalQuotient T ((QuasicoherentSheaf.pullback f).obj E).obj := by
  dsimp only
  simp only [quotientOfMap_def, Category.assoc]
  rw [pullbackHom_pullback_universalQuotient f E]
  refine (((pullbackCongr (pullbackHom_projection f E)).app E.obj).inv_hom_id_assoc _).trans ?_
  exact congrArg (fun k ↦ _ ≫ (pullback (projection T _)).map k ≫
    universalQuotient T ((QuasicoherentSheaf.pullback f).obj E).obj)
      (QuasicoherentSheaf.pullbackCompιIso_inv_app f E).symm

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

private theorem quotientOfMap_comp_classifyingMapTwistIso
    (hf : sectionOfQuotient L q ≫
      projection T ((QuasicoherentSheaf.pullback f).obj E).obj ≫ f = f)
    (hc : (sectionOfQuotient L q ≫ pullbackHom f E) ≫ projection S E.obj =
      sectionOfQuotient L q ≫ projection T ((QuasicoherentSheaf.pullback f).obj E).obj ≫ f) :
    quotientOfMap E (classifyingMap_projection f E L q) ≫
      (classifyingMapTwistIso f E L q).hom =
    (pullbackCongr hf).inv.app E.obj ≫ quotientOfMap E hc ≫
      (pullbackComp (sectionOfQuotient L q) (pullbackHom f E)).inv.app
        (twistingSheaf S E.obj 1).obj ≫
      (pullback (sectionOfQuotient L q)).map (pullbackHomTwistingSheafHom f E 1) ≫
      (sectionOfQuotientTwistIso L q).hom := by
  rw [classifyingMapTwistIso_hom, pullbackHomTwistingSheafIso_hom]
  rw [quotientOfMap_congr_assoc E (classifyingMap_def f E L q) hf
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
  have hf : a ≫ t ≫ f = f := by rw [← Category.assoc, ha, Category.id_comp]
  have hc : (a ≫ b) ≫ projection S E.obj = a ≫ t ≫ f := by rw [Category.assoc, hb]
  have h := quotientOfMap_pullbackHom E f
  have hφ : φ ≫ (pullbackCompIsoId ha).inv.app ((QuasicoherentSheaf.pullback f).obj E).obj =
      (pullbackCompIsoId ha).inv.app ((pullback f).obj E.obj) ≫
        (pullback a).map ((pullback t).map φ) :=
    (pullbackCompIsoId ha).inv.naturality φ
  rw [quotientOfMap_comp_classifyingMapTwistIso f E L q hf hc]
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
  have hbase : quotientOfMap E hb ≫ pullbackHomTwistingSheafHom f E 1 =
      (pullbackComp t f).inv.app E.obj ≫ (pullback t).map φ ≫
        universalQuotient T ((QuasicoherentSheaf.pullback f).obj E).obj := h
  rw [he, hbase]
  simp only [Functor.map_comp, Category.assoc]
  rw [section_pullbackComp_inv_app_assoc ha hf E.obj]
  calc
    _ = φ ≫ (pullbackCompIsoId ha).inv.app _ ≫
        (pullback a).map (universalQuotient T ((QuasicoherentSheaf.pullback f).obj E).obj) ≫
        (sectionOfQuotientTwistIso L q).hom := (reassoc_of% hφ.symm) _
    _ = _ := by
      -- The section equation writes the quotient source as the underlying quasi-coherent pullback.
      erw [pullback_universalQuotient_sectionOfQuotient L q]

end ClassifyingMap

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
