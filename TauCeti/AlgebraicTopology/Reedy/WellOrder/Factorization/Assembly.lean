/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Reedy.WellOrder.Factorization.Recursion

import TauCeti.CategoryTheory.NatTrans
import Mathlib.CategoryTheory.Limits.Final.Type

/-!
# Assembling recursive factorizations on a well-order

The compatible family of interval factorizations determines a factorization on the whole order.
Its stage equations exhibit the left factor as a relative-latching map.
The declarations in `CategoryTheory.MorphismProperty.WellOrder` are auxiliary API for
the Reedy factorization and lifting constructions; no model structure is assumed.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite

universe w v u

namespace CategoryTheory.MorphismProperty.WellOrder.FactorizationOn

open SmallObject SuccStruct

variable {J : Type w} [LinearOrder J]
  {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w, w} C] [HasPushouts C]
  {X Y : J ⥤ C} {φ : X ⟶ Y} {I J' : MorphismProperty C} [HasFactorization I J']

omit [HasColimitsOfSize.{w, w} C]
  [HasPushouts C] [HasFactorization I J'] in
/-- The strict-prefix factorization determined by a global section. -/
private noncomputable abbrev prefixFactorization (x : (factorizationPresheaf φ).sections) (j : J) :
    Factorisation (subsetMap φ (Set.Iio j)) :=
  glue (Set.Iio j).subtypeVal_monotone.functor
    ((Set.Iio j).subtypeVal_monotone.functor.op.sectionsPrecomp x)

private noncomputable abbrev ExtendsPrefix (x : (factorizationPresheaf φ).sections) (j : J) :
    Prop :=
  ∃ hf : MapFactorizationData I J' (corner (prefixFactorization x j)),
    x.val (Opposite.op j) = FactorizationOn.extend (prefixFactorization x j) hf

section RecursiveStages

variable [OrderBot J] [SuccOrder J] [WellFoundedLT J]

omit [HasColimitsOfSize.{w, w} C] [HasPushouts C] [SuccOrder J] [WellFoundedLT J] in
private lemma prefixFactorization_bot (x : (factorizationPresheaf φ).sections) :
    prefixFactorization x (⊥ : J) = empty := by
  have hZ : (prefixFactorization x (⊥ : J)).mid = (empty (φ := φ)).mid := by
    refine CategoryTheory.Functor.hext
      (fun a ↦ (not_lt_bot a.property).elim) ?_
    intro a
    exact (not_lt_bot a.property).elim
  apply Factorisation.ext hZ
  -- The empty source diagram is definitionally unchanged.
  · refine NatTrans.heq_of_heq_app rfl hZ _ _ ?_
    intro a
    exact (not_lt_bot a.property).elim
  -- The empty target diagram is definitionally unchanged.
  · refine NatTrans.heq_of_heq_app hZ rfl _ _ ?_
    intro a
    exact (not_lt_bot a.property).elim

private lemma transfiniteSection_eq_prefixFactorization_extend_isMin
    (j : J) (hj : IsMin j) :
    ExtendsPrefix (I := I) (J' := J') (transfiniteSection (φ := φ) (I := I) (J' := J')) j := by
  let x := transfiniteSection (φ := φ) (I := I) (J' := J')
  obtain rfl : j = ⊥ := by simpa using hj
  refine ⟨factorizationData I J' (corner (prefixFactorization x ⊥)), ?_⟩
  have he := (inductionData (φ := φ) (I := I) (J' := J')).sectionsMk_val_op_bot
    (initial (φ := φ) (I := I) (J' := J'))
  -- Unfold `transfiniteSection` and fold `prefixFactorization` to rewrite the empty prefix.
  change x.val (Opposite.op (⊥ : J)) = FactorizationOn.extend (prefixFactorization x ⊥) _
  rw [prefixFactorization_bot]
  simpa only [x, transfiniteSection, initial] using he

private lemma transfiniteSection_eq_prefixFactorization_extend_succ
    (j : J) (hj : ¬IsMax j) :
    ExtendsPrefix (I := I) (J' := J')
      (transfiniteSection (φ := φ) (I := I) (J' := J')) (Order.succ j) := by
  let x := transfiniteSection (φ := φ) (I := I) (J' := J')
  let e := (default : (inductionData (φ := φ) (I := I) (J' := J')).Extension
    (initial (φ := φ) (I := I) (J' := J')) (Order.succ j))
  let d₀ := (factorizationPresheaf φ).map
    (homOfLE (Order.lt_succ_of_not_isMax hj).le).op e.val
  let x' := closedSection hj d₀
  have hx : x' = (Set.Iio (Order.succ j)).subtypeVal_monotone.functor.op.sectionsPrecomp x := by
    apply Subtype.ext
    funext ⟨i, hi⟩
    simpa only [x', d₀, Functor.sectionsPrecomp, ← comp_apply, ← Functor.map_comp] using!
      x.property (homOfLE hi.le).op
  refine ⟨factorizationData I J' (corner (prefixFactorization x (Order.succ j))), ?_⟩
  have he := e.map_succ j (Order.lt_succ_of_not_isMax hj)
  -- Unfold `transfiniteSection` and fold `prefixFactorization` to compare the glued prefixes.
  change x.val (Opposite.op (Order.succ j)) =
    FactorizationOn.extend (prefixFactorization x (Order.succ j)) _
  have hprefix : prefixFactorization x (Order.succ j) =
    glue (Set.Iio (Order.succ j)).subtypeVal_monotone.functor x' :=
    (congrArg (glue (Set.Iio (Order.succ j)).subtypeVal_monotone.functor) hx).symm
  rw [hprefix]
  simpa only [x, transfiniteSection, Functor.WellOrderInductionData.sectionsMk,
    homOfLE_refl, op_id, map_id, id_apply, e, x', d₀, inductionData] using! he

private lemma transfiniteSection_eq_prefixFactorization_extend_isSuccLimit
    (j : J) (hj : Order.IsSuccLimit j) :
    ExtendsPrefix (I := I) (J' := J') (transfiniteSection (φ := φ) (I := I) (J' := J')) j := by
  let x := transfiniteSection (φ := φ) (I := I) (J' := J')
  let e := (default : (inductionData (φ := φ) (I := I) (J' := J')).Extension
    (initial (φ := φ) (I := I) (J' := J')) j)
  let x' : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙
    factorizationPresheaf φ).sections :=
    { val := fun ⟨k, hk⟩ ↦ (factorizationPresheaf φ).map
        (homOfLE (hk.le.trans (le_refl j))).op e.val
      property := fun _ ↦ by
        dsimp
        rw [← comp_apply, ← Functor.map_comp]
        -- The two reindexing maps are equal after functoriality.
        rfl }
  have hx : x' = (Set.Iio j).subtypeVal_monotone.functor.op.sectionsPrecomp x := by
    apply Subtype.ext
    funext ⟨i, hi⟩
    simpa only [x', Functor.sectionsPrecomp] using! x.property (homOfLE hi.le).op
  refine ⟨factorizationData I J' (corner (prefixFactorization x j)), ?_⟩
  have he := e.map_limit j hj (le_refl j)
  -- Unfold `transfiniteSection` and fold `prefixFactorization` to compare the glued prefixes.
  change x.val (Opposite.op j) = FactorizationOn.extend (prefixFactorization x j) _
  have hprefix : prefixFactorization x j = glue (Set.Iio j).subtypeVal_monotone.functor x' :=
    (congrArg (glue (Set.Iio j).subtypeVal_monotone.functor) hx).symm
  rw [hprefix]
  simpa only [x, transfiniteSection, Functor.WellOrderInductionData.sectionsMk,
    homOfLE_refl, op_id, map_id, id_apply, e, x', inductionData] using! he

/-- Every stage of the recursive factorization is obtained by extending its canonical strict
prefix. -/
private lemma transfiniteSection_eq_prefixFactorization_extend (j : J) :
    ExtendsPrefix (I := I) (J' := J') (transfiniteSection (φ := φ) (I := I) (J' := J')) j := by
  induction j using SuccOrder.limitRecOn with
  | isMin j hj => exact transfiniteSection_eq_prefixFactorization_extend_isMin j hj
  | succ j hj _ => exact transfiniteSection_eq_prefixFactorization_extend_succ j hj
  | isSuccLimit j hj => exact transfiniteSection_eq_prefixFactorization_extend_isSuccLimit j hj

end RecursiveStages

/-- The global canonical factorization determined by a section. -/
private noncomputable abbrev totalFactorization (x : (factorizationPresheaf φ).sections) :
    Factorisation φ :=
  glue (𝟭 J) x

/-- The intermediate diagram determined by a global section of interval factorizations. -/
private noncomputable abbrev totalZ (x : (factorizationPresheaf φ).sections) : J ⥤ C :=
  (totalFactorization x).mid

/-- The first natural transformation determined by a global section. -/
private noncomputable abbrev totalI (x : (factorizationPresheaf φ).sections) : X ⟶ totalZ x :=
  (totalFactorization x).ι

/-- The second natural transformation determined by a global section. -/
private noncomputable abbrev totalP (x : (factorizationPresheaf φ).sections) : totalZ x ⟶ Y :=
  (totalFactorization x).π

omit [HasColimitsOfSize.{w, w} C]
  [HasPushouts C] [HasFactorization I J'] in
/-- The two global maps form a factorization. -/
private lemma totalI_comp_totalP (x : (factorizationPresheaf φ).sections) :
    totalI x ≫ totalP x = φ :=
  (totalFactorization x).ι_π

/-- The target latching diagrams agree under the closed-interval index comparison. -/
private noncomputable def totalTargetLatchingDiagramIso
    (x : (factorizationPresheaf φ).sections) (j : J) :
    (iicTopLatchingEquivalence j).functor ⋙ latchingDiagram (⊤ : MorphismProperty J) j ⋙
      totalZ x ≅ latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙
        ofCocone (targetCocone (prefixFactorization x j)) :=
  Functor.isoWhiskerLeft
    ((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).inverse ⋙
      (iicTopIioEquiv j).symm.equivalence.functor)
    (restrictionLTOfCoconeIso (targetCocone (prefixFactorization x j))).symm

/-- The intermediate latching objects agree under the closed-interval index comparison. -/
private noncomputable def totalTargetLatchingObjIso
    (x : (factorizationPresheaf φ).sections) (j : J) :
    MorphismProperty.latchingObj (⊤ : MorphismProperty (Set.Iic j))
      (ofCocone (targetCocone (prefixFactorization x j))) ⟨j, le_rfl⟩ ≅
    MorphismProperty.latchingObj (⊤ : MorphismProperty J) (totalZ x) j :=
  HasColimit.isoOfEquivalence (iicTopLatchingEquivalence j)
    (totalTargetLatchingDiagramIso x j)

omit [HasPushouts C] in
@[reassoc (attr := simp)]
private lemma ι_totalTargetLatchingObjIso_hom (x : (factorizationPresheaf φ).sections) (j : J)
    (u : (latchingIndex (⊤ : MorphismProperty (Set.Iic j))
      (⟨j, le_rfl⟩ : Set.Iic j)).FullSubcategory) :
    colimit.ι (latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙
      ofCocone (targetCocone (prefixFactorization x j))) u ≫
        (totalTargetLatchingObjIso x j).hom =
      (ofCoconeObjIso (targetCocone (prefixFactorization x j))
        ((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).inverse.obj u).val.val
        ((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).inverse.obj u).property).hom ≫
      colimit.ι (latchingDiagram (⊤ : MorphismProperty J) j ⋙ totalZ x)
        ((iicTopLatchingEquivalence j).functor.obj u) := by
  rw [totalTargetLatchingObjIso, HasColimit.ι_isoOfEquivalence_hom]
  -- Compute the component of `totalTargetLatchingDiagramIso`.
  rfl

omit [HasPushouts C] in
/-- The source comparison commutes with the two latching maps. -/
private lemma iicTopLatchingObjIso_hom_latchingMap (X : J ⥤ C) (j : J) :
    (iicTopLatchingObjIso X j).hom ≫ MorphismProperty.latchingMap (⊤ : MorphismProperty J) X j =
      MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))
        (subsetDiagram X (Set.Iic j)) ⟨j, le_rfl⟩ := by
  apply colimit.hom_ext
  intro u
  exact (Category.assoc _ _ _).symm.trans <|
    (congrArg (fun q ↦ q ≫ MorphismProperty.latchingMap (⊤ : MorphismProperty J) X j)
      (ι_iicTopLatchingObjIso_hom X j u)).trans <|
    (MorphismProperty.ι_latchingMap (W := ⊤) (X := X) (j := j)
      ((iicTopLatchingEquivalence j).functor.obj u)).trans <|
    (congrArg (fun q ↦ X.map q) (Subsingleton.elim _ _)).trans
      (MorphismProperty.ι_latchingMap (W := ⊤) (X := subsetDiagram X (Set.Iic j))
        (j := ⟨j, le_rfl⟩) u).symm

omit [HasColimitsOfSize.{w, w} C]
  [HasPushouts C] in
/-- The global first factor agrees with `topI` followed by the target comparison. -/
private lemma totalI_app_iicTop (x : (factorizationPresheaf φ).sections) (j : J)
    (u : (latchingIndex (⊤ : MorphismProperty (Set.Iic j))
      (⟨j, le_rfl⟩ : Set.Iic j)).FullSubcategory) :
    (totalI x).app ((iicTopLatchingEquivalence j).functor.obj u).obj.left =
      (topI (prefixFactorization x j)).app u.obj.left ≫
        (ofCoconeObjIso (targetCocone (prefixFactorization x j))
          ((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).inverse.obj u).val.val
          ((latchingIndexIioEquivalence (J := Set.Iic j)
            ⟨j, le_rfl⟩).inverse.obj u).property).hom := by
  let d := prefixFactorization x j
  let e := latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩
  have ht : (topI d).app u.obj.left = d.ι.app ⟨(e.inverse.obj u).val.val,
      (e.inverse.obj u).property⟩ ≫ (ofCoconeObjIso (targetCocone d)
        (e.inverse.obj u).val.val (e.inverse.obj u).property).inv :=
    topI_app_of_lt d _ _
  have hcancel : (topI d).app u.obj.left ≫ (ofCoconeObjIso (targetCocone d)
      (e.inverse.obj u).val.val (e.inverse.obj u).property).hom =
      d.ι.app ⟨(e.inverse.obj u).val.val, (e.inverse.obj u).property⟩ :=
    (congrArg (fun q ↦ q ≫ (ofCoconeObjIso (targetCocone d)
      (e.inverse.obj u).val.val (e.inverse.obj u).property).hom) ht).trans <|
    (Category.assoc _ _ _).trans <|
    (congrArg (fun q ↦ d.ι.app ⟨(e.inverse.obj u).val.val,
      (e.inverse.obj u).property⟩ ≫ q) (ofCoconeObjIso (targetCocone d)
        (e.inverse.obj u).val.val (e.inverse.obj u).property).inv_hom_id).trans
      (Category.comp_id _)
  have hdi : (totalI x).app ((iicTopLatchingEquivalence j).functor.obj u).obj.left =
      d.ι.app ⟨(e.inverse.obj u).val.val, (e.inverse.obj u).property⟩ := by
    -- Compute `totalI` and the first component of `glue`.
    rfl
  exact hdi.trans hcancel.symm

omit [HasPushouts C] in
/-- The comparisons commute with the latching maps induced by the first factor. -/
private lemma iicTopLatchingObjIso_hom_latchingObjMap_totalI
    (x : (factorizationPresheaf φ).sections) (j : J) :
    (iicTopLatchingObjIso X j).hom ≫ latchingObjMap (⊤ : MorphismProperty J) j (totalI x) =
      latchingObjMap (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩
        (topI (prefixFactorization x j)) ≫ (totalTargetLatchingObjIso x j).hom := by
  apply colimit.hom_ext
  intro u
  let d := prefixFactorization x j
  let e := latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩
  have htotal := totalI_app_iicTop x j u
  calc
    _ = (topI d).app u.obj.left ≫ (ofCoconeObjIso (targetCocone d)
        (e.inverse.obj u).val.val (e.inverse.obj u).property).hom ≫
        colimit.ι (latchingDiagram (⊤ : MorphismProperty J) j ⋙ totalZ x)
          ((iicTopLatchingEquivalence j).functor.obj u) := by
      exact (Category.assoc _ _ _).symm.trans <|
        (congrArg (fun q ↦ q ≫ latchingObjMap (⊤ : MorphismProperty J) j (totalI x))
          (ι_iicTopLatchingObjIso_hom X j u)).trans <|
        (MorphismProperty.ι_latchingObjMap _ _ _ _).trans <|
        (congrArg (fun q ↦ q ≫ colimit.ι
          (latchingDiagram (⊤ : MorphismProperty J) j ⋙ totalZ x)
            ((iicTopLatchingEquivalence j).functor.obj u)) htotal).trans (Category.assoc _ _ _)
    _ = (topI d).app u.obj.left ≫
        (colimit.ι (latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙
          ofCocone (targetCocone d)) u ≫ (totalTargetLatchingObjIso x j).hom) := by
      exact congrArg (fun q ↦ (topI d).app u.obj.left ≫ q)
        (ι_totalTargetLatchingObjIso_hom x j u).symm
    _ = (colimit.ι (latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙
        subsetDiagram X (Set.Iic j)) u ≫ latchingObjMap (⊤ : MorphismProperty (Set.Iic j))
          ⟨j, le_rfl⟩ (topI d)) ≫ (totalTargetLatchingObjIso x j).hom := by
      exact (Category.assoc _ _ _).symm.trans <|
        congrArg (fun q ↦ q ≫ (totalTargetLatchingObjIso x j).hom)
          (MorphismProperty.ι_latchingObjMap _ _ _ _).symm
    _ = _ := Category.assoc _ _ _

/-- The global pushout also presents the interval stage's relative-latching span. -/
private lemma totalStageIsPushout (x : (factorizationPresheaf φ).sections) (j : J) :
    IsPushout
      (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))
        (subsetDiagram X (Set.Iic j)) ⟨j, le_rfl⟩)
      (latchingObjMap (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩
        (topI (prefixFactorization x j)))
      (pushout.inl (MorphismProperty.latchingMap (⊤ : MorphismProperty J) X j)
        (latchingObjMap (⊤ : MorphismProperty J) j (totalI x)))
      ((totalTargetLatchingObjIso x j).hom ≫
        pushout.inr (MorphismProperty.latchingMap (⊤ : MorphismProperty J) X j)
          (latchingObjMap (⊤ : MorphismProperty J) j (totalI x))) :=
  (IsPushout.of_hasPushout _ _).of_iso'
    (iicTopLatchingObjIso X j) (Iso.refl _) (totalTargetLatchingObjIso x j) (Iso.refl _)
    (by simpa using iicTopLatchingObjIso_hom_latchingMap X j)
    (iicTopLatchingObjIso_hom_latchingObjMap_totalI x j) (by simp) (by simp)

/-- Comparison between the appended intermediate object and the corresponding global stage. -/
private noncomputable abbrev totalStageIso (x : (factorizationPresheaf φ).sections) (j : J)
    (hf : MapFactorizationData I J' (corner (prefixFactorization x j)))
    (hx : x.val (Opposite.op j) = FactorizationOn.extend (prefixFactorization x j) hf) :
    (ofCocone (newCocone (prefixFactorization x j) hf)).obj ⟨j, le_rfl⟩ ≅
      (totalZ x).obj j :=
  eqToIso (congrArg (fun e : Factorisation (subsetMap φ (Set.Iic j)) ↦
    e.mid.obj ⟨j, le_rfl⟩) hx).symm

/-- The relative-latching corner of the first global map at one stage. -/
private noncomputable def totalCorner (x : (factorizationPresheaf φ).sections) (j : J)
    (hf : MapFactorizationData I J' (corner (prefixFactorization x j)))
    (hx : x.val (Opposite.op j) = FactorizationOn.extend (prefixFactorization x j) hf) :
    relativeLatchingObj (⊤ : MorphismProperty J) j (totalI x) ⟶ (totalZ x).obj j :=
  (((totalStageIsPushout x j).isoPushout.hom ≫ hf.i) ≫
    (ofCoconeObjIsoPt (newCocone (prefixFactorization x j) hf)).inv) ≫
      (totalStageIso x j hf hx).hom

omit [HasFactorization I J'] in
@[reassoc (attr := simp)]
private lemma inl_totalCorner (x : (factorizationPresheaf φ).sections) (j : J)
    (hf : MapFactorizationData I J' (corner (prefixFactorization x j)))
    (hx : x.val (Opposite.op j) = FactorizationOn.extend (prefixFactorization x j) hf) :
    pushout.inl (MorphismProperty.latchingMap (⊤ : MorphismProperty J) X j)
      (latchingObjMap (⊤ : MorphismProperty J) j (totalI x)) ≫
        totalCorner x j hf hx = (totalI x).app j := by
  simp only [totalCorner, Category.assoc, IsPushout.inl_isoPushout_hom_assoc]
  -- Unfold `totalCorner` to expose the first component of `totalI`.
  change _ = (x.val (Opposite.op j)).ι.app ⟨j, le_rfl⟩
  rw [congr_ι_app hx]
  -- Unfold `totalStageIso` and the top component of `extendI`.
  change _ = (extendI (prefixFactorization x j) hf).app ⟨j, le_rfl⟩ ≫ _
  rw [extendI_app_top]
  simp only [totalStageIso, eqToIso, ← Category.assoc]

omit [HasPushouts C] in
/-- The target comparison reduces a global latching leg to the global transition map. -/
private lemma inv_ι_totalTargetLatchingObjIso_hom_latchingMap
    (x : (factorizationPresheaf φ).sections) (j : J)
    (s : Set.Iio (⟨j, le_rfl⟩ : Set.Iic j)) :
    (ofCoconeObjIso (targetCocone (prefixFactorization x j)) s.val.val s.property).inv ≫
      (((ofCoconeObjIso (targetCocone (prefixFactorization x j)) s.val.val s.property).hom ≫
        colimit.ι (latchingDiagram (⊤ : MorphismProperty J) j ⋙ totalZ x)
          ((iicTopLatchingEquivalence j).functor.obj
            ((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).functor.obj s))) ≫
          MorphismProperty.latchingMap (⊤ : MorphismProperty J) (totalZ x) j) =
      (totalZ x).map (homOfLE s.property.le) := by
  exact (congrArg (fun q ↦ (ofCoconeObjIso (targetCocone (prefixFactorization x j))
    s.val.val s.property).inv ≫ q) (Category.assoc _ _ _)).trans <|
    (Iso.inv_hom_id_assoc (ofCoconeObjIso (targetCocone (prefixFactorization x j))
      s.val.val s.property) _).trans <|
    (MorphismProperty.ι_latchingMap (W := ⊤) (X := totalZ x) (j := j) _).trans
      (congrArg (fun q ↦ (totalZ x).map q) (Subsingleton.elim _ _))

omit [HasFactorization I J'] in
@[reassoc (attr := simp)]
private lemma inr_totalCorner (x : (factorizationPresheaf φ).sections) (j : J)
    (hf : MapFactorizationData I J' (corner (prefixFactorization x j)))
    (hx : x.val (Opposite.op j) = FactorizationOn.extend (prefixFactorization x j) hf) :
    pushout.inr (MorphismProperty.latchingMap (⊤ : MorphismProperty J) X j)
      (latchingObjMap (⊤ : MorphismProperty J) j (totalI x)) ≫
        totalCorner x j hf hx =
      MorphismProperty.latchingMap (⊤ : MorphismProperty J) (totalZ x) j := by
  rw [← cancel_epi (totalTargetLatchingObjIso x j).hom]
  dsimp only [totalCorner]
  slice_lhs 1 3 => rw [← Category.assoc, (totalStageIsPushout x j).inr_isoPushout_hom]
  apply colimit.hom_ext
  intro u
  simp only [ι_totalTargetLatchingObjIso_hom_assoc]
  let s := (latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).inverse.obj u
  have hu := latchingIndexIioEquivalence_functor_obj_inverse_obj
    (J := Set.Iic j) ⟨j, le_rfl⟩ u
  -- Unfold `iicTopLatchingEquivalence` in the index equality `hu`.
  change (latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).functor.obj s = u at hu
  clear_value s
  cases hu
  conv_rhs => dsimp [iicTopLatchingEquivalence, iicTopIioEquiv,
    latchingIndexIioEquivalence, latchingIndexIioInverse, latchingIndexIioFunctor]
  -- Unfold `newCocone` and the second component of `totalP`.
  change _ = ((ofCoconeObjIso (targetCocone (prefixFactorization x j))
    s.val.val s.property).hom ≫ _) ≫ _
  apply (cancel_epi (ofCoconeObjIso (targetCocone (prefixFactorization x j))
    s.val.val s.property).inv).1
  apply Eq.trans ?_ (inv_ι_totalTargetLatchingObjIso_hom_latchingMap x j s).symm
  -- Unfold `totalZ` and the object equality in `compareObj`.
  change _ = eqToHom (compareObj (𝟭 J) x s.property.le) ≫ _
  rw [Functor.congr_hom (congrArg Factorisation.mid hx)]
  simp only [totalStageIso, eqToIso, ← Category.assoc]
  rw [ofCocone_map_to_top (newCocone (prefixFactorization x j) hf) s.val.val s.property]
  simp only [ofCoconeObjIso, ofCoconeObjIsoPt, ofCocone.objIso,
    ofCocone.objIsoPt, eqToIso]
  apply eq_of_heq; apply (eqToHom_comp_heq_iff _ _ _).2
  iterate 2 apply (comp_eqToHom_heq_iff _ _ _).2
  conv_rhs => rw [Category.assoc, Category.assoc]
  iterate 2 apply (heq_eqToHom_comp_iff _ _ _).2
  apply (heq_comp_eqToHom_iff _ _ _).2
  apply (heq_eqToHom_comp_iff _ _ _).2
  apply (heq_comp_eqToHom_iff _ _ _).2
  exact newCocone_ι_app_heq (prefixFactorization x j) hf s

section RecursiveAssembly

variable [OrderBot J] [SuccOrder J] [WellFoundedLT J]

/-- The first map of the recursive global factorization is in the Reedy left class. -/
private lemma totalI_reedyLeft [I.RespectsIso] : reedyLeft (⊤ : MorphismProperty J) I
    (totalI (transfiniteSection (φ := φ) (I := I) (J' := J'))) := by
  rw [reedyLeft_iff]
  intro j
  obtain ⟨hf, hx⟩ := transfiniteSection_eq_prefixFactorization_extend
    (φ := φ) (I := I) (J' := J') j
  rw [← eq_relativeLatchingMap (inl_totalCorner _ _ hf hx) (inr_totalCorner _ _ hf hx)]
  dsimp only [totalCorner]
  apply (I.cancel_right_of_respectsIso _ _).2
  apply (I.cancel_right_of_respectsIso _ _).2
  apply (I.cancel_left_of_respectsIso _ _).2
  exact hf.hi

/-- The second map of the recursive global factorization is levelwise in `J'`. -/
private lemma totalP_mem [J'.RespectsIso] (j : J) : J'
    ((totalP (transfiniteSection (φ := φ) (I := I) (J' := J'))).app j) := by
  obtain ⟨hf, hx⟩ := transfiniteSection_eq_prefixFactorization_extend (φ := φ) (I := I) (J' := J') j
  -- Unfold `totalP` to expose the recursive second component.
  change J' (((transfiniteSection (φ := φ) (I := I) (J' := J')).val (Opposite.op j)).π.app
    ⟨j, le_rfl⟩)
  rw [hx]
  let d := prefixFactorization (transfiniteSection (φ := φ) (I := I) (J' := J')) j
  -- Unfold `FactorizationOn.extend` to expose `extendP`.
  change J' ((extendP d hf).app ⟨j, le_rfl⟩)
  rw [extendP_app_top]
  let isoProof : IsIso (ofCoconeObjIsoPt (targetCocone d)).hom :=
    Iso.isIso_hom _
  apply (J'.cancel_left_of_respectsIso _ _).2
  apply (@MorphismProperty.cancel_right_of_respectsIso C _ J' _ _ _ _ hf.p
    (ofCoconeObjIsoPt (targetCocone d)).hom isoProof).2
  exact hf.hp

/-- The factorization of a morphism of diagrams obtained by transfinite recursion. -/
private noncomputable def recursiveFactorization [I.RespectsIso] [J'.RespectsIso] :
    MapFactorizationData (reedyLeft (⊤ : MorphismProperty J) I) (J'.functorCategory J) φ where
  Z := totalZ (transfiniteSection (φ := φ) (I := I) (J' := J'))
  i := totalI (transfiniteSection (φ := φ) (I := I) (J' := J'))
  p := totalP (transfiniteSection (φ := φ) (I := I) (J' := J'))
  fac := totalI_comp_totalP _
  hi := totalI_reedyLeft
  hp := totalP_mem

/-- Let `J` be a nonempty well-order and let `I` and `J'` be classes of morphisms of `C` that
respect isomorphisms, such that every morphism of `C` factors as one in `I` followed by one in
`J'`. Then every morphism of diagrams `J ⥤ C` factors as one whose relative latching maps are in
`I`, followed by one that is levelwise in `J'`. The instance
`CategoryTheory.MorphismProperty.hasFactorization_reedyLeft` includes the empty order. -/
lemma hasFactorization_reedyLeft_nonempty [I.RespectsIso] [J'.RespectsIso] :
    HasFactorization (reedyLeft (⊤ : MorphismProperty J) I) (J'.functorCategory J) where
  nonempty_mapFactorizationData _ := ⟨recursiveFactorization⟩

end RecursiveAssembly

end FactorizationOn

end CategoryTheory.MorphismProperty.WellOrder
