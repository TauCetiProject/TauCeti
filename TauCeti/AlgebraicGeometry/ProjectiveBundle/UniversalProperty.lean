/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.QuotientOfMap
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ext

/-!
# Universal property of a projective bundle

A map into a projective bundle over a specified base morphism is determined by
its pulled-back tautological quotient. The proof compares the degree-one sections
on each affine chart of the relative projective spectrum.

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

private def chart (U : S.AffineZariskiSite) :
    Proj ((symAlg S E.obj).gradedSectionsGrading U.toOpens) ⟶ projectiveBundle S E.obj :=
  (symAlg S E.obj).relativeProjCover.f U

private instance (U : S.AffineZariskiSite) : IsOpenImmersion (chart E U) :=
  (symAlg S E.obj).isOpenImmersion_relativeProjCover_f U

private theorem chart_preimage (U : S.AffineZariskiSite) :
    chart E U ⁻¹ᵁ (projection S E.obj ⁻¹ᵁ U.toOpens) = ⊤ := by
  have h : projection S E.obj ⁻¹ᵁ U.toOpens = (chart E U).opensRange :=
    (symAlg S E.obj).relativeProjToBase_preimage U
  rw [h, Scheme.Hom.preimage_opensRange]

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
  -- The target open `W` unfolds to the preimage required by the self-pullback equation.
  erw [Scheme.Hom.pullbackSectionsLE_self (projection S E.obj) E.obj U.toOpens s] at h
  have he := pullbackPushforwardAdjunction_homEquiv_app_apply i e.hom W x
  have hadj : (pullbackPushforwardAdjunction i).homEquiv _ _ e.hom =
      (A.relativeProjTwistingSheafGlueData 1).π U := by
    -- The isomorphism equation uses the cover map, which is bundled here as `i`.
    erw [A.pullbackRelativeProjTwistingSheafIso_hom 1 U, Equiv.apply_symm_apply]
  -- The adjunction equation types the target as a pushforward along the chart map `i`.
  erw [hadj] at he
  have hn := Hom.naturality_apply e.hom (homOfLE htop)
    (i.pullbackSections (twistingSheaf S E.obj 1).obj W x)
  refine (congrArg (e.hom.app ⊤)
    (Scheme.Hom.pullbackSectionsLE_apply i (twistingSheaf S E.obj 1).obj W ⊤ htop x)).trans
    (hn.trans ?_)
  -- The chart projection is applied to the same tautological quotient section `x`.
  erw [he] at h
  -- Restriction on the pushforward evaluates on the preimage in the chart.
  erw [h, Proj.res_toTwistingSheaf]

private def chartLift {a : T ⟶ projectiveBundle S E.obj}
    (ha : a ≫ projection S E.obj = f) (U : S.AffineZariskiSite) :
    (f ⁻¹ᵁ U.toOpens).toScheme ⟶ Proj ((symAlg S E.obj).gradedSectionsGrading U.toOpens) := by
  let A := symAlg S E.obj
  refine IsOpenImmersion.lift (chart E U) ((f ⁻¹ᵁ U.toOpens).ι ≫ a) ?_
  rintro _ ⟨x, rfl⟩
  -- Identify the affine chart's image with the preimage of the affine open.
  change ((f ⁻¹ᵁ U.toOpens).ι ≫ a) x ∈ (A.relativeProjCover.f U).opensRange
  rw [← A.relativeProjToBase_preimage]
  -- The point of the open subscheme is read as a point of the source.
  change (a ≫ projection S E.obj) x.val ∈ U.toOpens
  rw [ha]
  exact x.property

private theorem chartLift_comp_chart {a : T ⟶ projectiveBundle S E.obj}
    (ha : a ≫ projection S E.obj = f) (U : S.AffineZariskiSite) :
    chartLift E ha U ≫ chart E U = (f ⁻¹ᵁ U.toOpens).ι ≫ a :=
  IsOpenImmersion.lift_fac _ _ _

private theorem chartLift_toSpecCoeff {a : T ⟶ projectiveBundle S E.obj}
    (ha : a ≫ projection S E.obj = f) (U : S.AffineZariskiSite) :
    (chartLift E ha U ≫ Proj.toSpecCoeff ((symAlg S E.obj).gradedSectionsGrading U.toOpens)) ≫
        U.property.fromSpec = (f ⁻¹ᵁ U.toOpens).ι ≫ f := by
  have h : chart E U ≫ projection S E.obj =
      Proj.toSpecCoeff ((symAlg S E.obj).gradedSectionsGrading U.toOpens) ≫ U.property.fromSpec :=
    (symAlg S E.obj).relativeProjCover_f_relativeProjToBase U
  rw [Category.assoc, ← h, ← Category.assoc, chartLift_comp_chart E ha U, Category.assoc, ha]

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
  have hd := Scheme.Hom.pullbackCompIsoOfCommSq_mapIso_symm_hom_app_pullbackSectionsLE
    sq Q e h_i h_a hV (t s)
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
  have happ := congr($(he).app V x)
  -- The composite is typed using the underlying module of the quasi-coherent pullback.
  erw [Hom.comp_app, ConcreteCategory.comp_apply] at happ
  exact (Scheme.Hom.pullbackSectionsLE_naturality
    V.ι (quotientLine E a).obj V ⊤ (by simp) e.hom ((quotientOfMap E ha).app V x)).trans
      (congrArg (V.ι.pullbackSectionsLE (quotientLine E b).obj V ⊤ (by simp)) happ)

private theorem adjoin_range_chartDegreeOne_eq_top (U : S.AffineZariskiSite) :
    Algebra.adjoin Γ(S, U.toOpens)
      (Set.range fun s ↦ (chartDegreeOne S E.obj U s :
        DirectSum ℕ fun n ↦ Γ((symAlg S E.obj).X n, U.toOpens))) = ⊤ := by
  let F : QuasicoherentSheaf S := ⟨E.obj, inferInstance⟩
  let k := gradedSymmetricAlgebraXOneIso F
  have hsurj : Function.Surjective (chartDegreeOne S E.obj U) := by
    intro r
    obtain ⟨x, hx⟩ := DirectSum.mem_summand.mp r.property
    refine ⟨k.hom.app U.toOpens x, Subtype.ext ?_⟩
    dsimp only [chartDegreeOne]
    exact (congrArg (DirectSum.of _ 1)
      (Scheme.Modules.Iso.inv_app_hom_app_apply k U.toOpens x)).trans hx
  have hrange : Set.range (Subtype.val ∘ chartDegreeOne S E.obj U) =
      ((symAlg S E.obj).gradedSectionsGrading U.toOpens 1 : Set _) := by
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact (chartDegreeOne S E.obj U s).property
    · intro hx
      obtain ⟨s, hs⟩ := hsurj ⟨x, hx⟩
      exact ⟨s, congrArg Subtype.val hs⟩
  exact (congrArg (Algebra.adjoin Γ(S, U.toOpens)) hrange).trans
    (adjoin_gradedSectionsGrading_one_gradedSymmetricAlgebra_eq_top F U.property)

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
      chartLift E hb U ≫ Proj.toSpecCoeff ((symAlg S E.obj).gradedSectionsGrading U.toOpens) :=
    (cancel_mono U.property.fromSpec).mp
      ((chartLift_toSpecCoeff E ha U).trans (chartLift_toSpecCoeff E hb U).symm)
  have hchart : chartLift E ha U = chartLift E hb U := by
    refine Scheme.Hom.ext_of_pullback_toTwistingSheaf_one (chartDegreeOne S E.obj U)
      (adjoin_range_chartDegreeOne_eq_top E U)
      _ _ hbase (ea ≪≫ (pullback (V U).ι).mapIso e) eb fun s ↦ ?_
    simp only [Iso.trans_hom, Functor.mapIso_hom, Hom.comp_app,
      Scheme.Hom.pullbackSectionsLE_top]
    -- The recognition theorem writes sections using the preimage of the top open.
    erw [ConcreteCategory.comp_apply, hea s,
      restrict_quotientOfMap_app E ha hb e he U.toOpens s, heb s]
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
    -- The composite comparison uses the pullback twist underlying `quotientLine`.
    erw [Iso.trans_hom, Iso.symm_hom]
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [he, ← quotientOfMap_classifyingMap f E L q, Category.assoc]
    -- The comparison hom is written as `classifyingMapTwistIso`, which is `d`.
    erw [d.hom_inv_id, Category.comp_id]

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

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
