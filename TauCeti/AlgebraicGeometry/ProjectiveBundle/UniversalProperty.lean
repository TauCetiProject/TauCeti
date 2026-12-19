/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.QuotientOfMap.ClassifyingMap
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ext

/-!
# Universal property of a projective bundle

A map into a projective bundle over a specified base morphism is determined by
its pulled-back tautological quotient. The proof compares the degree-one sections
on each chart of the relative projective spectrum over an affine open of the base.

For a closed immersion `i : X ⟶ P(E)` over the base,
`existsUnique_lift_classifyingMap_iff_ker_le` characterizes the invertible quotients
that come from maps to `X` by vanishing of the defining ideal sheaf under the classifying map.

## References

* [The Stacks Project, Section 27.21, Projective bundles](https://stacks.math.columbia.edu/tag/01OA)
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

open _root_.AlgebraicGeometry Scheme.Modules

variable {S T : Scheme.{u}} {f : T ⟶ S} (E : QuasicoherentSheaf S)

private abbrev chart (U : S.AffineZariskiSite) :
    Proj ((symAlg S E.obj).gradedSectionsGrading U.toOpens) ⟶ projectiveBundle S E.obj :=
  (symAlg S E.obj).relativeProjCover.f U

private instance (U : S.AffineZariskiSite) : IsOpenImmersion (chart E U) :=
  (symAlg S E.obj).isOpenImmersion_relativeProjCover_f U

private theorem chart_preimage (U : S.AffineZariskiSite) :
    chart E U ⁻¹ᵁ (projection S E.obj ⁻¹ᵁ U.toOpens) = ⊤ := by
  have h := (symAlg S E.obj).relativeProjToBase_preimage U
  rw [← projection_def S E.obj] at h
  exact (congrArg (fun W ↦ chart E U ⁻¹ᵁ W) h).trans
    (Scheme.Hom.preimage_opensRange (chart E U))

private theorem chartTwistIso_app_pullbackSections (U : S.AffineZariskiSite)
    (s : Γ(E.obj, U.toOpens)) :
    ((symAlg S E.obj).pullbackRelativeProjTwistingSheafIso 1 U).hom.app ⊤
      ((chart E U).pullbackSectionsLE (twistingSheaf S E.obj 1).obj
        (projection S E.obj ⁻¹ᵁ U.toOpens) ⊤
        (chart_preimage E U).ge
        ((universalQuotient S E.obj).app _ ((projection S E.obj).pullbackSections E.obj _ s))) =
      Proj.toTwistingSheaf _ Nat.cast_one ⊤ (chartDegreeOne S E.obj U s) := by
  let A := symAlg S E.obj
  let i := chart E U
  let W := projection S E.obj ⁻¹ᵁ U.toOpens
  let htop : ⊤ ≤ i ⁻¹ᵁ W := (chart_preimage E U).ge
  let e := A.pullbackRelativeProjTwistingSheafIso 1 U
  let x := (universalQuotient S E.obj).app W ((projection S E.obj).pullbackSections E.obj _ s)
  have h := π_app_universalQuotient_app_pullbackSectionsLE S E.obj U s (W := W) le_rfl
  rw [Scheme.Hom.pullbackSectionsLE_self (projection S E.obj) E.obj U.toOpens s] at h
  have he := pullbackPushforwardAdjunction_homEquiv_app_apply i e.hom W x
  have hadj : (pullbackPushforwardAdjunction i).homEquiv _ _ e.hom =
      (A.relativeProjTwistingSheafGlueData 1).π U := by
    dsimp only [i, e]
    rw [A.pullbackRelativeProjTwistingSheafIso_hom 1 U]
    exact Equiv.apply_symm_apply _ _
  rw [hadj] at he
  have hn := Hom.naturality_apply e.hom (homOfLE htop)
    (i.pullbackSections (twistingSheaf S E.obj 1).obj W x)
  refine (congrArg (e.hom.app ⊤)
    (Scheme.Hom.pullbackSectionsLE_apply i (twistingSheaf S E.obj 1).obj W ⊤ htop x)).trans
    (hn.trans ?_)
  exact (congrArg (fun y ↦ (Proj.twistingSheaf _ 1).presheaf.map (homOfLE htop).op y)
    (he.symm.trans h)).trans (Proj.res_toTwistingSheaf Nat.cast_one _ _)

private def chartBaseMap (U : S.AffineZariskiSite) :
    (f ⁻¹ᵁ U.toOpens).toScheme ⟶ Spec Γ(S, U.toOpens) :=
  (f ∣_ U.toOpens) ≫ U.property.isoSpec.hom

private def chartLift {a : T ⟶ projectiveBundle S E.obj}
    (ha : a ≫ projection S E.obj = f) (U : S.AffineZariskiSite) :
    (f ⁻¹ᵁ U.toOpens).toScheme ⟶ Proj ((symAlg S E.obj).gradedSectionsGrading U.toOpens) := by
  refine ((symAlg S E.obj).isPullback_relativeProjCover_fromSpec U).lift
    (chartBaseMap (f := f) U) ((f ⁻¹ᵁ U.toOpens).ι ≫ a) ?_
  exact (f.morphismRestrict_isoSpec_hom_fromSpec U.property).trans
    ((congrArg ((f ⁻¹ᵁ U.toOpens).ι ≫ ·) ha.symm).trans
      (Category.assoc (f ⁻¹ᵁ U.toOpens).ι a (projection S E.obj)).symm)

private theorem chartLift_comp_chart {a : T ⟶ projectiveBundle S E.obj}
    (ha : a ≫ projection S E.obj = f) (U : S.AffineZariskiSite) :
    chartLift E ha U ≫ chart E U = (f ⁻¹ᵁ U.toOpens).ι ≫ a :=
  ((symAlg S E.obj).isPullback_relativeProjCover_fromSpec U).lift_snd _ _ _

private theorem exists_chartLiftTwistIso {a : T ⟶ projectiveBundle S E.obj}
    (ha : a ≫ projection S E.obj = f) (U : S.AffineZariskiSite) :
    ∃ e : (pullback (chartLift E ha U)).obj
          (Proj.twistingSheaf ((symAlg S E.obj).gradedSectionsGrading U.toOpens) 1) ≅
        (pullback (f ⁻¹ᵁ U.toOpens).ι).obj (quotientLine E a).obj,
      ∀ s : Γ(E.obj, U.toOpens),
        e.hom.app ⊤ ((chartLift E ha U).pullbackSections _
          ⊤ (Proj.toTwistingSheaf _ Nat.cast_one ⊤ (chartDegreeOne S E.obj U s))) =
        (f ⁻¹ᵁ U.toOpens).ι.pullbackSectionsLE (quotientLine E a).obj (f ⁻¹ᵁ U.toOpens)
          ⊤ (by simp) ((quotientOfMap E ha).app _
            (f.pullbackSections E.obj U.toOpens s)) := by
  let Q := (twistingSheaf S E.obj 1).obj
  let W := projection S E.obj ⁻¹ᵁ U.toOpens
  let V := f ⁻¹ᵁ U.toOpens
  let i := chart E U
  let l := chartLift E ha U
  let t (s : Γ(E.obj, U.toOpens)) : Γ(Q, W) :=
    (universalQuotient S E.obj).app W ((projection S E.obj).pullbackSections E.obj _ s)
  have h_i : ⊤ ≤ i ⁻¹ᵁ W := (chart_preimage E U).ge
  have h_a : V ≤ a ⁻¹ᵁ W := by rw [← Scheme.Hom.comp_preimage, ha]
  have h_comp : l ≫ i = V.ι ≫ a := chartLift_comp_chart E ha U
  have hV : ⊤ ≤ V.ι ⁻¹ᵁ V := by simp
  let sq : CommSq l V.ι i a := ⟨h_comp⟩
  let e := (symAlg S E.obj).pullbackRelativeProjTwistingSheafIso 1 U
  refine ⟨(pullback l).mapIso e.symm ≪≫ (pullbackCompIsoOfCommSq sq).app Q, fun s ↦ ?_⟩
  have hd := sq.pullbackCompIsoOfCommSq_mapIso_symm_hom_app_pullbackSectionsLE
    Q e h_i h_a l.preimage_top.ge hV (t s)
      (Proj.toTwistingSheaf _ Nat.cast_one ⊤ (chartDegreeOne S E.obj U s))
      (chartTwistIso_app_pullbackSections E U s)
  rw [Scheme.Hom.pullbackSectionsLE_top] at hd
  refine hd.trans ?_
  have hs := (quotientOfMap_app_pullbackSectionsLE E ha U.toOpens le_rfl s).symm
  have hsection := congrArg ((quotientOfMap E ha).app V)
    (Scheme.Hom.pullbackSectionsLE_self f E.obj U.toOpens s)
  exact congrArg (V.ι.pullbackSectionsLE _ V ⊤ hV) (hs.trans hsection)

private theorem restrict_quotientOfMap_app {a b : T ⟶ projectiveBundle S E.obj}
    (ha : a ≫ projection S E.obj = f) (hb : b ≫ projection S E.obj = f)
    (e : (quotientLine E a).obj ≅ (quotientLine E b).obj)
    (he : quotientOfMap E ha ≫ e.hom = quotientOfMap E hb)
    (U : S.Opens) (s : Γ(E.obj, U)) :
    let V := f ⁻¹ᵁ U
    ((pullback V.ι).map e.hom).app ⊤
      (V.ι.pullbackSectionsLE (quotientLine E a).obj V ⊤ (by simp)
        ((quotientOfMap E ha).app V (f.pullbackSections E.obj U s))) =
      V.ι.pullbackSectionsLE (quotientLine E b).obj V ⊤ (by simp)
        ((quotientOfMap E hb).app V (f.pullbackSections E.obj U s)) := by
  dsimp only
  let V := f ⁻¹ᵁ U
  let x := f.pullbackSections E.obj U s
  have happ :=
    (ConcreteCategory.comp_apply ((quotientOfMap E ha).app V) (e.hom.app V) x).symm.trans
      ((ConcreteCategory.congr_hom (Hom.comp_app (U := V) (quotientOfMap E ha) e.hom) x).symm.trans
        (congrArg (fun m ↦ m.app V x) he))
  exact (Scheme.Hom.pullbackSectionsLE_naturality
    V.ι (quotientLine E a).obj V ⊤ (by simp) e.hom ((quotientOfMap E ha).app V x)).trans
      (congrArg (V.ι.pullbackSectionsLE (quotientLine E b).obj V ⊤ (by simp)) happ)

/-- Maps to a projective bundle over the same base are equal when their invertible
quotients are isomorphic compatibly with the quotient maps. -/
theorem eq_of_quotientOfMap_iso {a b : T ⟶ projectiveBundle S E.obj}
    (ha : a ≫ projection S E.obj = f) (hb : b ≫ projection S E.obj = f)
    (e : (quotientLine E a).obj ≅ (quotientLine E b).obj)
    (he : quotientOfMap E ha ≫ e.hom = quotientOfMap E hb) :
    a = b := by
  let V (U : S.AffineZariskiSite) := f ⁻¹ᵁ U.toOpens
  have hcover : IsOpenCover V := f.iSup_preimage_eq_top (iSup_affineOpens_eq_top S)
  refine (T.openCoverOfIsOpenCover V hcover).hom_ext _ _ fun index ↦ ?_
  let U : S.AffineZariskiSite := index
  -- The open cover maps are the inclusions of the preimages of the affine opens.
  change (V U).ι ≫ a = (V U).ι ≫ b
  obtain ⟨ea, hea⟩ := exists_chartLiftTwistIso E ha U
  obtain ⟨eb, heb⟩ := exists_chartLiftTwistIso E hb U
  have hbase :
      chartLift E ha U ≫ Proj.toSpecCoeff ((symAlg S E.obj).gradedSectionsGrading U.toOpens) =
      chartLift E hb U ≫ Proj.toSpecCoeff ((symAlg S E.obj).gradedSectionsGrading U.toOpens) := by
    have hfst {c : T ⟶ projectiveBundle S E.obj} (hc : c ≫ projection S E.obj = f) :
        chartLift E hc U ≫ Proj.toSpecCoeff ((symAlg S E.obj).gradedSectionsGrading U.toOpens) =
          chartBaseMap (f := f) U :=
      ((symAlg S E.obj).isPullback_relativeProjCover_fromSpec U).lift_fst _ _ _
    exact (hfst ha).trans (hfst hb).symm
  have hchart : chartLift E ha U = chartLift E hb U := by
    refine Scheme.Hom.ext_of_pullback_toTwistingSheaf_one (chartDegreeOne S E.obj U)
      (adjoin_range_chartDegreeOne_eq_top S E.obj U)
      _ _ hbase (ea ≪≫ (pullback (V U).ι).mapIso e) eb fun s ↦ ?_
    simp only [Iso.trans_hom, Functor.mapIso_hom, Hom.comp_app,
      Scheme.Hom.pullbackSectionsLE_top]
    exact (ConcreteCategory.comp_apply (ea.hom.app ⊤) (((pullback (V U).ι).map e.hom).app ⊤)
      _).trans ((congrArg (fun x ↦ ((pullback (V U).ι).map e.hom).app ⊤ x) (hea s)).trans
        ((restrict_quotientOfMap_app E ha hb e he U.toOpens s).trans (heb s).symm))
  exact (chartLift_comp_chart E ha U).symm.trans
    ((congrArg (· ≫ chart E U) hchart).trans (chartLift_comp_chart E hb U))

/-- A morphism over the base is the classifying map of an invertible quotient precisely
when its pulled-back tautological quotient identifies with that quotient. -/
theorem eq_classifyingMap_iff {a : T ⟶ projectiveBundle S E.obj}
    (ha : a ≫ projection S E.obj = f) (L : InvertibleSheaf T)
    (q : ((QuasicoherentSheaf.pullback f).obj E).obj ⟶ L.obj) [Epi q] :
    a = classifyingMap f E L q ↔ ∃ e : (quotientLine E a).obj ≅ L.obj,
      quotientOfMap E ha ≫ e.hom = (QuasicoherentSheaf.pullbackCompιIso f).inv.app E ≫ q := by
  constructor
  · intro h
    subst a
    exact ⟨classifyingMapTwistIso f E L q, quotientOfMap_classifyingMap f E L q⟩
  · rintro ⟨e, he⟩
    let d := classifyingMapTwistIso f E L q
    apply eq_of_quotientOfMap_iso E ha (classifyingMap_projection f E L q) (e ≪≫ d.symm)
    let p := quotientOfMap E (classifyingMap_projection f E L q)
    have hp : p ≫ d.hom = (QuasicoherentSheaf.pullbackCompιIso f).inv.app E ≫ q :=
      quotientOfMap_classifyingMap f E L q
    have hquot : quotientOfMap E ha ≫ e.hom = p ≫ d.hom := he.trans hp.symm
    exact (Category.assoc (quotientOfMap E ha) e.hom d.inv).symm.trans
      ((Iso.comp_inv_eq d).mpr hquot)

/-- The classifying map of an invertible quotient is unique over the base. -/
theorem existsUnique_classifyingMap (L : InvertibleSheaf T)
    (q : ((QuasicoherentSheaf.pullback f).obj E).obj ⟶ L.obj) [Epi q] :
    ∃! a : {a : T ⟶ projectiveBundle S E.obj // a ≫ projection S E.obj = f},
      ∃ e : (quotientLine E a.val).obj ≅ L.obj,
        quotientOfMap E a.property ≫ e.hom =
          (QuasicoherentSheaf.pullbackCompιIso f).inv.app E ≫ q := by
  refine ⟨⟨classifyingMap f E L q, classifyingMap_projection f E L q⟩,
    ⟨classifyingMapTwistIso f E L q, quotientOfMap_classifyingMap f E L q⟩, ?_⟩
  intro a h
  exact Subtype.ext ((eq_classifyingMap_iff E a.property L q).mpr h)

/-- For a closed immersion `i : X ⟶ P(E)` over `S`, an invertible quotient `q : f^* E ⟶ L`
comes from a unique map to `X` over `f` if and only if its classifying map kills the defining
ideal sheaf of `X`. The isomorphism of quotient lines must respect the quotient maps. -/
theorem existsUnique_lift_classifyingMap_iff_ker_le {X : Scheme.{u}} {p : X ⟶ S}
    (i : X ⟶ projectiveBundle S E.obj) [IsClosedImmersion i] (hi : i ≫ projection S E.obj = p)
    (L : InvertibleSheaf T) (q : ((QuasicoherentSheaf.pullback f).obj E).obj ⟶ L.obj) [Epi q] :
    (∃! a : {a : T ⟶ X // a ≫ p = f},
      ∃ e : (quotientLine E (a.val ≫ i)).obj ≅ L.obj,
        quotientOfMap E (f := f) (a := a.val ≫ i) (by rw [Category.assoc, hi, a.property]) ≫
          e.hom = (QuasicoherentSheaf.pullbackCompιIso f).inv.app E ≫ q) ↔
      i.ker ≤ (classifyingMap f E L q).ker := by
  simp only [← eq_classifyingMap_iff]
  constructor
  · rintro ⟨a, ha, -⟩
    rw [← ha]
    exact Scheme.Hom.le_ker_comp _ _
  · intro hk
    refine ⟨⟨IsClosedImmersion.lift _ _ hk, ?_⟩, IsClosedImmersion.lift_fac _ _ hk, ?_⟩
    · rw [← hi, IsClosedImmersion.lift_fac_assoc, classifyingMap_projection]
    · intro a ha
      apply Subtype.ext
      rw [← cancel_mono i, ha, IsClosedImmersion.lift_fac]

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
