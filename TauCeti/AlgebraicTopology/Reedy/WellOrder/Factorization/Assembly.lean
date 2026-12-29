/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Reedy.WellOrder.Factorization.Recursion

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
/-- Restrict a global recursive section to the stages below `j`. -/
private def prefixSection (x : (factorizationPresheaf φ).sections) (j : J) :
    ((Set.Iio j).subtypeVal_monotone.functor.op ⋙ factorizationPresheaf φ).sections where
  val i := x.val (Opposite.op i.unop.val)
  property f := x.property ((Set.Iio j).subtypeVal_monotone.functor.op.map f)

omit [HasColimitsOfSize.{w, w} C]
  [HasPushouts C] [HasFactorization I J'] in
/-- The strict-prefix factorization determined by a global section. -/
private noncomputable abbrev prefixFactorization (x : (factorizationPresheaf φ).sections) (j : J) :
    FactorizationOn φ (Set.Iio j) :=
  glue (prefixSection x j)

omit [HasColimitsOfSize.{w, w} C]
  [HasPushouts C] [HasFactorization I J'] in
/-- The canonical strict prefix restricts to the corresponding global stage. -/
private lemma prefixFactorization_restrictIicOfLT (x : (factorizationPresheaf φ).sections) {i j : J}
    (hi : i < j) : (prefixFactorization x j).restrictIicOfLT hi = x.val (Opposite.op i) := by
  exact restrictIicOfLT_glue (prefixSection x j) hi

section RecursiveStages

variable [OrderBot J] [SuccOrder J] [WellFoundedLT J]

private lemma transfiniteSection_eq_prefixFactorization_extend_isMin
    (j : J) (hj : IsMin j) :
    ∃ hf : MapFactorizationData I J'
        (corner (prefixFactorization (transfiniteSection (φ := φ) (I := I) (J' := J')) j)),
      (transfiniteSection (φ := φ) (I := I) (J' := J')).val (Opposite.op j) =
        (prefixFactorization (transfiniteSection (φ := φ) (I := I) (J' := J')) j).extend hf := by
  let x := transfiniteSection (φ := φ) (I := I) (J' := J')
  obtain rfl : j = ⊥ := by simpa using hj
  have hpre : prefixFactorization x (⊥ : J) = empty := by
    have hZ : (prefixFactorization x (⊥ : J)).Z = (empty (φ := φ)).Z := by
      refine CategoryTheory.Functor.hext
        (fun a ↦ (not_lt_bot a.property).elim) ?_
      intro a
      exact (not_lt_bot a.property).elim
    apply FactorizationOn.ext hZ
    · refine natTrans_heq_of_heq_app rfl hZ _ _ ?_
      intro a
      exact (not_lt_bot a.property).elim
    · refine natTrans_heq_of_heq_app hZ rfl _ _ ?_
      intro a
      exact (not_lt_bot a.property).elim
  refine ⟨factorizationData I J' (corner (prefixFactorization x ⊥)), ?_⟩
  have he := (inductionData (φ := φ) (I := I) (J' := J')).sectionsMk_val_op_bot
    (initial (φ := φ) (I := I) (J' := J'))
  -- Unfold `transfiniteSection` and fold `prefixFactorization` to rewrite the empty prefix.
  change x.val (Opposite.op (⊥ : J)) = (prefixFactorization x ⊥).extend _
  rw [hpre]
  simpa only [x, transfiniteSection, initial] using he

private lemma transfiniteSection_eq_prefixFactorization_extend_succ
    (j : J) (hj : ¬IsMax j) :
    ∃ hf : MapFactorizationData I J'
        (corner (prefixFactorization (transfiniteSection (φ := φ) (I := I) (J' := J'))
          (Order.succ j))),
      (transfiniteSection (φ := φ) (I := I) (J' := J')).val (Opposite.op (Order.succ j)) =
        (prefixFactorization (transfiniteSection (φ := φ) (I := I) (J' := J'))
          (Order.succ j)).extend hf := by
  let x := transfiniteSection (φ := φ) (I := I) (J' := J')
  let e := (default : (inductionData (φ := φ) (I := I) (J' := J')).Extension
    (initial (φ := φ) (I := I) (J' := J')) (Order.succ j))
  let d₀ := (factorizationPresheaf φ).map
    (homOfLE (Order.lt_succ_of_not_isMax hj).le).op e.val
  let x' := closedSection hj d₀
  have hx : x' = prefixSection x (Order.succ j) := by
    apply Subtype.ext
    funext ⟨i, hi⟩
    simpa only [x', d₀, prefixSection, ← comp_apply, ← Functor.map_comp] using!
      x.property (homOfLE hi.le).op
  refine ⟨factorizationData I J' (corner (prefixFactorization x (Order.succ j))), ?_⟩
  have he := e.map_succ j (Order.lt_succ_of_not_isMax hj)
  -- Unfold `transfiniteSection` and fold `prefixFactorization` to compare the glued prefixes.
  change x.val (Opposite.op (Order.succ j)) = (prefixFactorization x (Order.succ j)).extend _
  rw [show prefixFactorization x (Order.succ j) = glue x' from (congrArg glue hx).symm]
  simpa only [x, transfiniteSection, Functor.WellOrderInductionData.sectionsMk,
    homOfLE_refl, op_id, map_id, id_apply, e, x', d₀, inductionData] using! he

private lemma transfiniteSection_eq_prefixFactorization_extend_isSuccLimit
    (j : J) (hj : Order.IsSuccLimit j) :
    ∃ hf : MapFactorizationData I J'
        (corner (prefixFactorization (transfiniteSection (φ := φ) (I := I) (J' := J')) j)),
      (transfiniteSection (φ := φ) (I := I) (J' := J')).val (Opposite.op j) =
        (prefixFactorization (transfiniteSection (φ := φ) (I := I) (J' := J')) j).extend hf := by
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
        rfl }
  have hx : x' = prefixSection x j := by
    apply Subtype.ext
    funext ⟨i, hi⟩
    simpa only [x', prefixSection] using! x.property (homOfLE hi.le).op
  refine ⟨factorizationData I J' (corner (prefixFactorization x j)), ?_⟩
  have he := e.map_limit j hj (le_refl j)
  -- Unfold `transfiniteSection` and fold `prefixFactorization` to compare the glued prefixes.
  change x.val (Opposite.op j) = (prefixFactorization x j).extend _
  rw [show prefixFactorization x j = glue x' from (congrArg glue hx).symm]
  simpa only [x, transfiniteSection, Functor.WellOrderInductionData.sectionsMk,
    homOfLE_refl, op_id, map_id, id_apply, e, x', inductionData] using! he

/-- Every stage of the recursive factorization is obtained by extending its canonical strict
prefix. -/
private lemma transfiniteSection_eq_prefixFactorization_extend (j : J) :
    ∃ hf : MapFactorizationData I J'
        (corner (prefixFactorization (transfiniteSection (φ := φ) (I := I) (J' := J')) j)),
      (transfiniteSection (φ := φ) (I := I) (J' := J')).val (Opposite.op j) =
        (prefixFactorization (transfiniteSection (φ := φ) (I := I) (J' := J')) j).extend hf := by
  induction j using SuccOrder.limitRecOn with
  | isMin j hj => exact transfiniteSection_eq_prefixFactorization_extend_isMin j hj
  | succ j hj _ => exact transfiniteSection_eq_prefixFactorization_extend_succ j hj
  | isSuccLimit j hj => exact transfiniteSection_eq_prefixFactorization_extend_isSuccLimit j hj

end RecursiveStages

omit [HasColimitsOfSize.{w, w} C]
  [HasPushouts C] [HasFactorization I J'] in
/-- Equality of intermediate objects coming from compatibility of a global section. -/
private lemma totalCompareObj (x : (factorizationPresheaf φ).sections) {i j : J} (h : i ≤ j) :
    (x.val (Opposite.op i)).Z.obj ⟨i, le_rfl⟩ = (x.val (Opposite.op j)).Z.obj ⟨i, h⟩ := by
  have hx := x.property (homOfLE h).op
  exact (Functor.congr_obj (congrArg FactorizationOn.Z hx) ⟨i, le_rfl⟩).symm

omit [HasColimitsOfSize.{w, w} C]
  [HasPushouts C] [HasFactorization I J'] in
/-- Compatibility of a map to the current top at two global stages. -/
private lemma total_stage_Z_map_to_top (x : (factorizationPresheaf φ).sections) {i j k : J}
    (hij : i ≤ j) (hjk : j ≤ k) :
    (x.val (Opposite.op j)).Z.map (homOfLE hij : (⟨i, hij⟩ : Set.Iic j) ⟶ ⟨j, le_rfl⟩) =
      eqToHom (totalCompareObj x hij).symm ≫ eqToHom (totalCompareObj x (hij.trans hjk)) ≫
        (x.val (Opposite.op k)).Z.map (homOfLE hij :
          (⟨i, hij.trans hjk⟩ : Set.Iic k) ⟶ ⟨j, hjk⟩) ≫
        eqToHom (totalCompareObj x hjk).symm := by
  have hx := x.property (homOfLE hjk).op
  convert congr_Z_map hx.symm (homOfLE hij :
    (⟨i, hij⟩ : Set.Iic j) ⟶ ⟨j, le_rfl⟩) using 1; cat_disch

omit [HasColimitsOfSize.{w, w} C]
  [HasPushouts C] [HasFactorization I J'] in
/-- Compatibility of the first map at two global stages. -/
private lemma total_stage_i_app (x : (factorizationPresheaf φ).sections) {i j : J} (h : i ≤ j) :
    (x.val (Opposite.op i)).i.app ⟨i, le_rfl⟩ =
      (x.val (Opposite.op j)).i.app ⟨i, h⟩ ≫ eqToHom (totalCompareObj x h).symm := by
  have hx := x.property (homOfLE h).op
  have hc := congr_i_app hx ⟨i, le_rfl⟩
  apply (Iso.eq_comp_inv (eqToIso (totalCompareObj x h))).2
  -- Unfold `totalI` and the `eqToHom` component of `totalCompareObj`.
  change (x.val (Opposite.op i)).i.app ⟨i, le_rfl⟩ ≫ eqToHom (totalCompareObj x h) =
    (x.val (Opposite.op j)).i.app ⟨i, h⟩
  exact hc.symm

omit [HasColimitsOfSize.{w, w} C]
  [HasPushouts C] [HasFactorization I J'] in
/-- Compatibility of the second map at two global stages. -/
private lemma total_stage_p_app (x : (factorizationPresheaf φ).sections) {i j : J} (h : i ≤ j) :
    (x.val (Opposite.op i)).p.app ⟨i, le_rfl⟩ =
      eqToHom (totalCompareObj x h) ≫ (x.val (Opposite.op j)).p.app ⟨i, h⟩ := by
  have hx := x.property (homOfLE h).op
  have hc := congr_p_app hx ⟨i, le_rfl⟩
  apply (Iso.eq_inv_comp (eqToIso (totalCompareObj x h)).symm).2
  -- Unfold `totalP` and the `eqToHom` component of `totalCompareObj`.
  change eqToHom (totalCompareObj x h).symm ≫ (x.val (Opposite.op i)).p.app ⟨i, le_rfl⟩ =
    (x.val (Opposite.op j)).p.app ⟨i, h⟩
  exact hc.symm

omit [HasColimitsOfSize.{w, w} C]
  [HasPushouts C] [HasFactorization I J'] in
/-- The intermediate diagram determined by a global section of interval factorizations. -/
private noncomputable abbrev totalZ (x : (factorizationPresheaf φ).sections) : J ⥤ C where
  obj j := (x.val (Opposite.op j)).Z.obj ⟨j, le_rfl⟩
  map {i j} f := eqToHom (totalCompareObj x (leOfHom f)) ≫
    (x.val (Opposite.op j)).Z.map (homOfLE (leOfHom f) :
      (⟨i, leOfHom f⟩ : Set.Iic j) ⟶ ⟨j, le_rfl⟩)
  map_id i := by
    dsimp
    simp
  map_comp {i j k} f g := by
    have hcomp := (x.val (Opposite.op k)).Z.map_comp
      (homOfLE (leOfHom f) : (⟨i, (leOfHom f).trans (leOfHom g)⟩ :
        Set.Iic k) ⟶ ⟨j, leOfHom g⟩)
      (homOfLE (leOfHom g) : (⟨j, leOfHom g⟩ : Set.Iic k) ⟶ ⟨k, le_rfl⟩)
    rw [total_stage_Z_map_to_top x (leOfHom f) (leOfHom g)]
    cat_disch

omit [HasColimitsOfSize.{w, w} C]
  [HasPushouts C] [HasFactorization I J'] in
/-- The first natural transformation determined by a global section. -/
private noncomputable abbrev totalI (x : (factorizationPresheaf φ).sections) : X ⟶ totalZ x where
  app j := (x.val (Opposite.op j)).i.app ⟨j, le_rfl⟩
  naturality {i j} f := by
    -- Unfold `totalI` and the map of `subsetDiagram`.
    change (subsetDiagram X (Set.Iic j)).map
        (homOfLE (leOfHom f) : (⟨i, leOfHom f⟩ : Set.Iic j) ⟶ ⟨j, le_rfl⟩) ≫
        (x.val (Opposite.op j)).i.app ⟨j, le_rfl⟩ =
      (x.val (Opposite.op i)).i.app ⟨i, le_rfl⟩ ≫
        (eqToHom (totalCompareObj x (leOfHom f)) ≫
          (x.val (Opposite.op j)).Z.map (homOfLE (leOfHom f) :
            (⟨i, leOfHom f⟩ : Set.Iic j) ⟶ ⟨j, le_rfl⟩))
    rw [(x.val (Opposite.op j)).i.naturality
      (homOfLE (leOfHom f) : (⟨i, leOfHom f⟩ : Set.Iic j) ⟶ ⟨j, le_rfl⟩),
      total_stage_i_app x (leOfHom f)]
    cat_disch

omit [HasColimitsOfSize.{w, w} C]
  [HasPushouts C] [HasFactorization I J'] in
/-- The second natural transformation determined by a global section. -/
private noncomputable abbrev totalP (x : (factorizationPresheaf φ).sections) : totalZ x ⟶ Y where
  app j := (x.val (Opposite.op j)).p.app ⟨j, le_rfl⟩
  naturality {i j} f := by
    -- Unfold `totalP` and the map of `totalZ`.
    change (eqToHom (totalCompareObj x (leOfHom f)) ≫
        (x.val (Opposite.op j)).Z.map (homOfLE (leOfHom f) :
          (⟨i, leOfHom f⟩ : Set.Iic j) ⟶ ⟨j, le_rfl⟩)) ≫
        (x.val (Opposite.op j)).p.app ⟨j, le_rfl⟩ =
      (x.val (Opposite.op i)).p.app ⟨i, le_rfl⟩ ≫
        (subsetDiagram Y (Set.Iic j)).map
          (homOfLE (leOfHom f) : (⟨i, leOfHom f⟩ : Set.Iic j) ⟶ ⟨j, le_rfl⟩)
    rw [Category.assoc, (x.val (Opposite.op j)).p.naturality
      (homOfLE (leOfHom f) : (⟨i, leOfHom f⟩ : Set.Iic j) ⟶ ⟨j, le_rfl⟩),
      total_stage_p_app x (leOfHom f)]
    cat_disch

omit [HasColimitsOfSize.{w, w} C]
  [HasPushouts C] [HasFactorization I J'] in
/-- The two global maps form a factorization. -/
private lemma totalI_comp_totalP (x : (factorizationPresheaf φ).sections) :
    totalI x ≫ totalP x = φ := by
  apply NatTrans.ext
  funext j
  exact fac_app (x.val (Opposite.op j)) ⟨j, le_rfl⟩


omit [HasColimitsOfSize.{w, w} C]
  [HasPushouts C] [HasFactorization I J'] in
/-- Restricting the global intermediate diagram to a strict prefix agrees with its glued prefix. -/
private lemma restriction_totalZ (x : (factorizationPresheaf φ).sections) (j : J) :
    restriction (totalZ x) j = (prefixFactorization x j).Z := by
  rfl

omit [HasColimitsOfSize.{w, w} C]
  [HasPushouts C] [HasFactorization I J'] in
/-- Restricting the first global map agrees with the first map of its glued prefix. -/
private lemma restrictionMap_totalI (x : (factorizationPresheaf φ).sections) (j : J) :
    restrictionMap (totalI x) j = (prefixFactorization x j).i := by
  rfl

/-- The target latching diagrams agree under the closed-interval index comparison. -/
private noncomputable def totalTargetLatchingDiagramIso
    (x : (factorizationPresheaf φ).sections) (j : J) :
    (iicTopLatchingEquivalence j).functor ⋙ latchingDiagram (⊤ : MorphismProperty J) j ⋙
      totalZ x ≅ latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙
        ofCocone (targetCocone (prefixFactorization x j)) := by
  let d := prefixFactorization x j
  let e := latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩
  exact NatIso.ofComponents (fun u ↦ (ofCoconeObjIso (targetCocone d)
    (e.inverse.obj u).val.val (e.inverse.obj u).property).symm) (by
    intro a b f
    exact (ofCoconeObjIso_inv_naturality (targetCocone d)
      (e.inverse.obj a).val.val (e.inverse.obj b).val.val
      (leOfHom (e.inverse.map f)) (e.inverse.obj b).property).symm)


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
  rfl

omit [HasPushouts C] in
/-- The source comparison commutes with the two upstream latching maps. -/
private lemma iicTopLatchingObjIso_hom_latchingMap (X : J ⥤ C) (j : J) :
    (iicTopLatchingObjIso X j).hom ≫ MorphismProperty.latchingMap (⊤ : MorphismProperty J) X j =
      MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))
        (iicDiagram X j) ⟨j, le_rfl⟩ := by
  apply colimit.hom_ext
  intro u
  exact (Category.assoc _ _ _).symm.trans <|
    (congrArg (fun q ↦ q ≫ MorphismProperty.latchingMap (⊤ : MorphismProperty J) X j)
      (ι_iicTopLatchingObjIso_hom X j u)).trans <|
    (MorphismProperty.ι_latchingMap (W := ⊤) (X := X) (j := j)
      ((iicTopLatchingEquivalence j).functor.obj u)).trans <|
    (congrArg (fun q ↦ X.map q) (Subsingleton.elim _ _)).trans
      (MorphismProperty.ι_latchingMap (W := ⊤) (X := iicDiagram X j)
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
  have ht : (topI d).app u.obj.left = d.i.app ⟨(e.inverse.obj u).val.val,
      (e.inverse.obj u).property⟩ ≫ (ofCoconeObjIso (targetCocone d)
        (e.inverse.obj u).val.val (e.inverse.obj u).property).inv :=
    toLast_app_of_lt _ _ _ _ _ _
  have hcancel : (topI d).app u.obj.left ≫ (ofCoconeObjIso (targetCocone d)
      (e.inverse.obj u).val.val (e.inverse.obj u).property).hom =
      d.i.app ⟨(e.inverse.obj u).val.val, (e.inverse.obj u).property⟩ :=
    (congrArg (fun q ↦ q ≫ (ofCoconeObjIso (targetCocone d)
      (e.inverse.obj u).val.val (e.inverse.obj u).property).hom) ht).trans <|
    (Category.assoc _ _ _).trans <|
    (congrArg (fun q ↦ d.i.app ⟨(e.inverse.obj u).val.val,
      (e.inverse.obj u).property⟩ ≫ q) (ofCoconeObjIso (targetCocone d)
        (e.inverse.obj u).val.val (e.inverse.obj u).property).inv_hom_id).trans
      (Category.comp_id _)
  have hdi : (totalI x).app ((iicTopLatchingEquivalence j).functor.obj u).obj.left =
      d.i.app ⟨(e.inverse.obj u).val.val, (e.inverse.obj u).property⟩ := by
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
        iicDiagram X j) u ≫ latchingObjMap (⊤ : MorphismProperty (Set.Iic j))
          ⟨j, le_rfl⟩ (topI d)) ≫ (totalTargetLatchingObjIso x j).hom := by
      exact (Category.assoc _ _ _).symm.trans <|
        congrArg (fun q ↦ q ≫ (totalTargetLatchingObjIso x j).hom)
          (MorphismProperty.ι_latchingObjMap _ _ _ _).symm
    _ = _ := Category.assoc _ _ _


/-- The global pushout also presents the interval stage's relative-latching span. -/
private lemma totalStageIsPushout (x : (factorizationPresheaf φ).sections) (j : J) :
    IsPushout
      (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))
        (iicDiagram X j) ⟨j, le_rfl⟩)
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

/-- The global and interval-stage relative-latching objects are isomorphic. -/
private noncomputable def totalRelativeObjIso (x : (factorizationPresheaf φ).sections) (j : J) :
    relativeLatchingObj (⊤ : MorphismProperty J) j (totalI x) ≅
      relativeLatchingObj (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩
        (topI (prefixFactorization x j)) :=
  (totalStageIsPushout x j).isoIsPushout _ _ (IsPushout.of_hasPushout _ _)

@[reassoc (attr := simp)]
private lemma inl_totalRelativeObjIso_hom (x : (factorizationPresheaf φ).sections) (j : J) :
    pushout.inl (MorphismProperty.latchingMap (⊤ : MorphismProperty J) X j)
      (latchingObjMap (⊤ : MorphismProperty J) j (totalI x)) ≫
        (totalRelativeObjIso x j).hom =
      pushout.inl (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))
        (iicDiagram X j) ⟨j, le_rfl⟩)
        (latchingObjMap (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩
          (topI (prefixFactorization x j))) :=
  (totalStageIsPushout x j).inl_isoIsPushout_hom _ _ _

@[reassoc]
private lemma inr_totalRelativeObjIso_hom (x : (factorizationPresheaf φ).sections) (j : J) :
    ((totalTargetLatchingObjIso x j).hom ≫
      pushout.inr (MorphismProperty.latchingMap (⊤ : MorphismProperty J) X j)
        (latchingObjMap (⊤ : MorphismProperty J) j (totalI x))) ≫
      (totalRelativeObjIso x j).hom =
    pushout.inr (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))
      (iicDiagram X j) ⟨j, le_rfl⟩)
      (latchingObjMap (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩
        (topI (prefixFactorization x j))) :=
  (totalStageIsPushout x j).inr_isoIsPushout_hom _ _ _


/-- Comparison between the appended intermediate object and the corresponding global stage. -/
private noncomputable abbrev totalStageIso (x : (factorizationPresheaf φ).sections) (j : J)
    (hf : MapFactorizationData I J' (corner (prefixFactorization x j)))
    (hx : x.val (Opposite.op j) = (prefixFactorization x j).extend hf) :
    (ofCocone (newCocone (prefixFactorization x j) hf)).obj ⟨j, le_rfl⟩ ≅
      (totalZ x).obj j :=
  eqToIso (congrArg (fun e : FactorizationOn φ (Set.Iic j) ↦ e.Z.obj ⟨j, le_rfl⟩) hx).symm

/-- The upstream relative-latching corner of the first global map at one stage. -/
private noncomputable def totalCorner (x : (factorizationPresheaf φ).sections) (j : J)
    (hf : MapFactorizationData I J' (corner (prefixFactorization x j)))
    (hx : x.val (Opposite.op j) = (prefixFactorization x j).extend hf) :
    relativeLatchingObj (⊤ : MorphismProperty J) j (totalI x) ⟶ (totalZ x).obj j :=
  (((totalRelativeObjIso x j).hom ≫ hf.i) ≫
    (ofCoconeObjIsoPt (newCocone (prefixFactorization x j) hf)).inv) ≫
      (totalStageIso x j hf hx).hom

omit [HasFactorization I J'] in
@[reassoc (attr := simp)]
private lemma inl_totalCorner (x : (factorizationPresheaf φ).sections) (j : J)
    (hf : MapFactorizationData I J' (corner (prefixFactorization x j)))
    (hx : x.val (Opposite.op j) = (prefixFactorization x j).extend hf) :
    pushout.inl (MorphismProperty.latchingMap (⊤ : MorphismProperty J) X j)
      (latchingObjMap (⊤ : MorphismProperty J) j (totalI x)) ≫
        totalCorner x j hf hx = (totalI x).app j := by
  simp only [totalCorner, Category.assoc, inl_totalRelativeObjIso_hom_assoc]
  -- Unfold `totalCorner` to expose the first component of `totalI`.
  change _ = (x.val (Opposite.op j)).i.app ⟨j, le_rfl⟩
  rw [congr_i_app hx]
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
/-- A strict-prefix `newCocone` leg is the corresponding upstream corner leg. -/
private lemma newCocone_ι_app_heq (d : FactorizationOn φ (Set.Iio j))
    (hf : MapFactorizationData I J' (corner d))
    (s : Set.Iio (⟨j, le_rfl⟩ : Set.Iic j)) :
    ((colimit.ι (latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙
      ofCocone (targetCocone d))
      ((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).functor.obj s) ≫
        pushout.inr (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))
          (iicDiagram X j) ⟨j, le_rfl⟩) (latchingObjMap ⊤ ⟨j, le_rfl⟩ (topI d))) ≫ hf.i) ≍
      (newCocone d hf).ι.app ⟨s.val.val, s.property⟩ := by
  simp only [newCocone, ofCoconeObjIso, ofCocone.objIso, eqToIso]
  apply (heq_eqToHom_comp_iff _ _ _).2
  have hs : topIio s.val.val s.property = s := by
    apply Subtype.ext
    rfl
  have hcol := colimit.eqToHom_comp_ι_assoc
    (latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙
      ofCocone (targetCocone d))
    (congrArg (fun q ↦ (latchingIndexIioEquivalence (J := Set.Iic j)
      ⟨j, le_rfl⟩).functor.obj q) hs.symm)
    (pushout.inr (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))
      (iicDiagram X j) ⟨j, le_rfl⟩) (latchingObjMap ⊤ ⟨j, le_rfl⟩ (topI d)) ≫ hf.i)
  exact (heq_of_eq (Category.assoc _ _ _)).trans
    ((heq_of_eq hcol.symm).trans (eqToHom_comp_heq _ _)).symm

omit [HasFactorization I J'] in
@[reassoc (attr := simp)]
private lemma inr_totalCorner (x : (factorizationPresheaf φ).sections) (j : J)
    (hf : MapFactorizationData I J' (corner (prefixFactorization x j)))
    (hx : x.val (Opposite.op j) = (prefixFactorization x j).extend hf) :
    pushout.inr (MorphismProperty.latchingMap (⊤ : MorphismProperty J) X j)
      (latchingObjMap (⊤ : MorphismProperty J) j (totalI x)) ≫
        totalCorner x j hf hx =
      MorphismProperty.latchingMap (⊤ : MorphismProperty J) (totalZ x) j := by
  rw [← cancel_epi (totalTargetLatchingObjIso x j).hom]
  simp only [totalCorner, Category.assoc, inr_totalRelativeObjIso_hom_assoc]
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
  -- Unfold `totalZ` and the object equality in `totalCompareObj`.
  change _ = eqToHom (totalCompareObj x _) ≫ _
  rw [congr_Z_map hx]
  simp only [totalStageIso, eqToIso, ← Category.assoc]
  rw [ofCocone_map_to_top (newCocone (prefixFactorization x j) hf) s.val.val s.property]
  simp only [ofCoconeObjIso, ofCoconeObjIsoPt, ofCocone.objIso,
    ofCocone.objIsoPt, eqToIso]
  apply eq_of_heq
  apply (eqToHom_comp_heq_iff _ _ _).2
  apply (comp_eqToHom_heq_iff _ _ _).2
  apply (comp_eqToHom_heq_iff _ _ _).2
  conv_rhs => rw [Category.assoc]
  conv_rhs => rw [Category.assoc]
  apply (heq_eqToHom_comp_iff _ _ _).2
  apply (heq_eqToHom_comp_iff _ _ _).2
  apply (heq_comp_eqToHom_iff _ _ _).2
  apply (heq_eqToHom_comp_iff _ _ _).2
  apply (heq_comp_eqToHom_iff _ _ _).2
  exact newCocone_ι_app_heq (prefixFactorization x j) hf s

omit [HasFactorization I J'] in
/-- The stage corner is the upstream relative-latching map. -/
private lemma totalCorner_eq_relativeLatchingMap (x : (factorizationPresheaf φ).sections) (j : J)
    (hf : MapFactorizationData I J' (corner (prefixFactorization x j)))
    (hx : x.val (Opposite.op j) = (prefixFactorization x j).extend hf) :
    totalCorner x j hf hx = MorphismProperty.relativeLatchingMap (⊤ : MorphismProperty J) j
      (totalI x) := by
  apply pushout.hom_ext
  · rw [inl_totalCorner, MorphismProperty.inl_relativeLatchingMap]
  · rw [inr_totalCorner, MorphismProperty.inr_relativeLatchingMap]

section RecursiveAssembly

variable [OrderBot J] [SuccOrder J] [WellFoundedLT J]

/-- The first map of the recursive global factorization is in the Reedy left class. -/
private lemma totalI_reedyLeft [I.RespectsIso] : reedyLeft (⊤ : MorphismProperty J) I
    (totalI (transfiniteSection (φ := φ) (I := I) (J' := J'))) := by
  rw [reedyLeft_iff]
  intro j
  have hfun : I (((relativeLatchingFunctor C ⊤ j).obj
      (Arrow.mk (totalI (transfiniteSection (φ := φ) (I := I) (J' := J'))))).hom) =
      I (MorphismProperty.relativeLatchingMap (⊤ : MorphismProperty J) j
        (totalI (transfiniteSection (φ := φ) (I := I) (J' := J')))) :=
    congrArg (fun a ↦ I a.hom) (relativeLatchingFunctor_obj (A := C) (W := ⊤) (j := j)
      (Arrow.mk (totalI (transfiniteSection (φ := φ) (I := I) (J' := J')))))
  rw [← hfun]
  apply (Iff.of_eq hfun).mpr
  obtain ⟨hf, hx⟩ := transfiniteSection_eq_prefixFactorization_extend
    (φ := φ) (I := I) (J' := J') j
  rw [← totalCorner_eq_relativeLatchingMap _ _ hf hx]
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
  change J' (((transfiniteSection (φ := φ) (I := I) (J' := J')).val (Opposite.op j)).p.app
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

/-- The named factorization obtained by transfinite recursion. -/
private noncomputable def recursiveFactorization [I.RespectsIso] [J'.RespectsIso] :
    MapFactorizationData (reedyLeft (⊤ : MorphismProperty J) I) (J'.functorCategory J) φ where
  Z := totalZ (transfiniteSection (φ := φ) (I := I) (J' := J'))
  i := totalI (transfiniteSection (φ := φ) (I := I) (J' := J'))
  p := totalP (transfiniteSection (φ := φ) (I := I) (J' := J'))
  fac := totalI_comp_totalP _
  hi := totalI_reedyLeft
  hp := totalP_mem

/-- Recursive factorization supplies the Reedy/levelwise weak factorization classes. -/
instance hasFactorization_reedyLeft_nonempty [I.RespectsIso] [J'.RespectsIso] :
    HasFactorization (reedyLeft (⊤ : MorphismProperty J) I) (J'.functorCategory J) where
  nonempty_mapFactorizationData _ := ⟨recursiveFactorization⟩

end RecursiveAssembly

end FactorizationOn

end CategoryTheory.MorphismProperty.WellOrder
