/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Projective.WellOrder.FactorizationRecursion

/-!
# Assembling recursive factorizations on a well-order

The compatible family of interval factorizations determines a factorization on the whole order.
Its stage equations exhibit the left factor as a relative-latching map.
-/

-- Later map statements compute objects of these diagram functors and cocones.
@[expose] public section

open CategoryTheory Limits MorphismProperty Opposite

universe w v u

namespace HomotopicalAlgebra.Projective.WellOrder.FactorizationOn

open SmallObject SuccStruct

variable {J : Type w} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
  {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w, w} C] [HasPushouts C]
  {X Y : J ⥤ C} {φ : X ⟶ Y} {I J' : MorphismProperty C} [HasFactorization I J']

omit [OrderBot J] [SuccOrder J] [WellFoundedLT J] [HasColimitsOfSize.{w, w} C]
  [HasPushouts C] [HasFactorization I J'] in
/-- Restrict a global recursive section to the stages below `j`. -/
def prefixSection (x : (factorizationPresheaf φ).sections) (j : J) :
    ((Set.Iio j).subtypeVal_monotone.functor.op ⋙ factorizationPresheaf φ).sections where
  val i := x.val (op i.unop.val)
  property f := x.property ((Set.Iio j).subtypeVal_monotone.functor.op.map f)

omit [OrderBot J] [SuccOrder J] [WellFoundedLT J] [HasColimitsOfSize.{w, w} C]
  [HasPushouts C] [HasFactorization I J'] in
/-- The strict-prefix factorization determined by a global section. -/
noncomputable abbrev prefixFactorization (x : (factorizationPresheaf φ).sections) (j : J) :
    FactorizationOn φ (Set.Iio j) :=
  glue (prefixSection x j)

omit [OrderBot J] [SuccOrder J] [WellFoundedLT J] [HasColimitsOfSize.{w, w} C]
  [HasPushouts C] [HasFactorization I J'] in
/-- The canonical strict prefix restricts to the corresponding global stage. -/
lemma prefixFactorization_restrictIicOfLT (x : (factorizationPresheaf φ).sections) {i j : J}
    (hi : i < j) : (prefixFactorization x j).restrictIicOfLT hi = x.val (op i) := by
  exact restrictIicOfLT_glue (prefixSection x j) hi

private lemma transfiniteSection_eq_prefixFactorization_extend_isMin
    (j : J) (hj : IsMin j) :
    ∃ hf : MapFactorizationData I J'
        (corner (prefixFactorization (transfiniteSection (φ := φ) (I := I) (J' := J')) j)),
      (transfiniteSection (φ := φ) (I := I) (J' := J')).val (op j) =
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
  -- Fold the chosen section so that its empty prefix can be rewritten.
  change x.val (op (⊥ : J)) = (prefixFactorization x ⊥).extend _
  rw [hpre]
  simpa only [x, transfiniteSection, initial] using he

private lemma transfiniteSection_eq_prefixFactorization_extend_succ
    (j : J) (hj : ¬IsMax j) :
    ∃ hf : MapFactorizationData I J'
        (corner (prefixFactorization (transfiniteSection (φ := φ) (I := I) (J' := J'))
          (Order.succ j))),
      (transfiniteSection (φ := φ) (I := I) (J' := J')).val (op (Order.succ j)) =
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
  -- Fold the chosen section before comparing the two glued prefixes.
  change x.val (op (Order.succ j)) = (prefixFactorization x (Order.succ j)).extend _
  rw [show prefixFactorization x (Order.succ j) = glue x' from (congrArg glue hx).symm]
  simpa only [x, transfiniteSection, Functor.WellOrderInductionData.sectionsMk,
    homOfLE_refl, op_id, map_id, id_apply, e, x', d₀, inductionData] using! he

private lemma transfiniteSection_eq_prefixFactorization_extend_isSuccLimit
    (j : J) (hj : Order.IsSuccLimit j) :
    ∃ hf : MapFactorizationData I J'
        (corner (prefixFactorization (transfiniteSection (φ := φ) (I := I) (J' := J')) j)),
      (transfiniteSection (φ := φ) (I := I) (J' := J')).val (op j) =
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
  -- Fold the chosen section before comparing the two glued prefixes.
  change x.val (op j) = (prefixFactorization x j).extend _
  rw [show prefixFactorization x j = glue x' from (congrArg glue hx).symm]
  simpa only [x, transfiniteSection, Functor.WellOrderInductionData.sectionsMk,
    homOfLE_refl, op_id, map_id, id_apply, e, x', inductionData] using! he

/-- Every stage of the recursive factorization is obtained by extending its canonical strict
prefix. -/
lemma transfiniteSection_eq_prefixFactorization_extend (j : J) :
    ∃ hf : MapFactorizationData I J'
        (corner (prefixFactorization (transfiniteSection (φ := φ) (I := I) (J' := J')) j)),
      (transfiniteSection (φ := φ) (I := I) (J' := J')).val (op j) =
        (prefixFactorization (transfiniteSection (φ := φ) (I := I) (J' := J')) j).extend hf := by
  induction j using SuccOrder.limitRecOn with
  | isMin j hj => exact transfiniteSection_eq_prefixFactorization_extend_isMin j hj
  | succ j hj _ => exact transfiniteSection_eq_prefixFactorization_extend_succ j hj
  | isSuccLimit j hj => exact transfiniteSection_eq_prefixFactorization_extend_isSuccLimit j hj

omit [OrderBot J] [SuccOrder J] [WellFoundedLT J] [HasColimitsOfSize.{w, w} C]
  [HasPushouts C] [HasFactorization I J'] in
/-- Equality of intermediate objects coming from compatibility of a global section. -/
lemma totalCompareObj (x : (factorizationPresheaf φ).sections) {i j : J} (h : i ≤ j) :
    (x.val (op i)).Z.obj ⟨i, le_rfl⟩ = (x.val (op j)).Z.obj ⟨i, h⟩ := by
  have hx := x.property (homOfLE h).op
  exact (Functor.congr_obj (congrArg FactorizationOn.Z hx) ⟨i, le_rfl⟩).symm

omit [OrderBot J] [SuccOrder J] [WellFoundedLT J] [HasColimitsOfSize.{w, w} C]
  [HasPushouts C] [HasFactorization I J'] in
/-- Compatibility of a map to the current top at two global stages. -/
lemma total_stage_Z_map_to_top (x : (factorizationPresheaf φ).sections) {i j k : J}
    (hij : i ≤ j) (hjk : j ≤ k) :
    (x.val (op j)).Z.map (homOfLE hij : (⟨i, hij⟩ : Set.Iic j) ⟶ ⟨j, le_rfl⟩) =
      eqToHom (totalCompareObj x hij).symm ≫ eqToHom (totalCompareObj x (hij.trans hjk)) ≫
        (x.val (op k)).Z.map (homOfLE hij :
          (⟨i, hij.trans hjk⟩ : Set.Iic k) ⟶ ⟨j, hjk⟩) ≫
        eqToHom (totalCompareObj x hjk).symm := by
  have hx := x.property (homOfLE hjk).op
  convert congr_Z_map hx.symm (homOfLE hij :
    (⟨i, hij⟩ : Set.Iic j) ⟶ ⟨j, le_rfl⟩) using 1; cat_disch

omit [OrderBot J] [SuccOrder J] [WellFoundedLT J] [HasColimitsOfSize.{w, w} C]
  [HasPushouts C] [HasFactorization I J'] in
/-- Compatibility of the first map at two global stages. -/
lemma total_stage_i_app (x : (factorizationPresheaf φ).sections) {i j : J} (h : i ≤ j) :
    (x.val (op i)).i.app ⟨i, le_rfl⟩ =
      (x.val (op j)).i.app ⟨i, h⟩ ≫ eqToHom (totalCompareObj x h).symm := by
  have hx := x.property (homOfLE h).op
  have hc := congr_i_app hx ⟨i, le_rfl⟩
  apply (Iso.eq_comp_inv (eqToIso (totalCompareObj x h))).2
  change (x.val (op i)).i.app ⟨i, le_rfl⟩ ≫ eqToHom (totalCompareObj x h) =
    (x.val (op j)).i.app ⟨i, h⟩
  exact hc.symm

omit [OrderBot J] [SuccOrder J] [WellFoundedLT J] [HasColimitsOfSize.{w, w} C]
  [HasPushouts C] [HasFactorization I J'] in
/-- Compatibility of the second map at two global stages. -/
lemma total_stage_p_app (x : (factorizationPresheaf φ).sections) {i j : J} (h : i ≤ j) :
    (x.val (op i)).p.app ⟨i, le_rfl⟩ =
      eqToHom (totalCompareObj x h) ≫ (x.val (op j)).p.app ⟨i, h⟩ := by
  have hx := x.property (homOfLE h).op
  have hc := congr_p_app hx ⟨i, le_rfl⟩
  apply (Iso.eq_inv_comp (eqToIso (totalCompareObj x h)).symm).2
  change eqToHom (totalCompareObj x h).symm ≫ (x.val (op i)).p.app ⟨i, le_rfl⟩ =
    (x.val (op j)).p.app ⟨i, h⟩
  exact hc.symm

omit [OrderBot J] [SuccOrder J] [WellFoundedLT J] [HasColimitsOfSize.{w, w} C]
  [HasPushouts C] [HasFactorization I J'] in
/-- The intermediate diagram determined by a global section of interval factorizations. -/
noncomputable abbrev totalZ (x : (factorizationPresheaf φ).sections) : J ⥤ C where
  obj j := (x.val (op j)).Z.obj ⟨j, le_rfl⟩
  map {i j} f := eqToHom (totalCompareObj x (leOfHom f)) ≫
    (x.val (op j)).Z.map (homOfLE (leOfHom f) :
      (⟨i, leOfHom f⟩ : Set.Iic j) ⟶ ⟨j, le_rfl⟩)
  map_id i := by
    dsimp
    simp
  map_comp {i j k} f g := by
    have hcomp := (x.val (op k)).Z.map_comp
      (homOfLE (leOfHom f) : (⟨i, (leOfHom f).trans (leOfHom g)⟩ :
        Set.Iic k) ⟶ ⟨j, leOfHom g⟩)
      (homOfLE (leOfHom g) : (⟨j, leOfHom g⟩ : Set.Iic k) ⟶ ⟨k, le_rfl⟩)
    rw [total_stage_Z_map_to_top x (leOfHom f) (leOfHom g)]
    cat_disch

omit [OrderBot J] [SuccOrder J] [WellFoundedLT J] [HasColimitsOfSize.{w, w} C]
  [HasPushouts C] [HasFactorization I J'] in
/-- The first natural transformation determined by a global section. -/
noncomputable abbrev totalI (x : (factorizationPresheaf φ).sections) : X ⟶ totalZ x where
  app j := (x.val (op j)).i.app ⟨j, le_rfl⟩
  naturality {i j} f := by
    change (subsetDiagram X (Set.Iic j)).map
        (homOfLE (leOfHom f) : (⟨i, leOfHom f⟩ : Set.Iic j) ⟶ ⟨j, le_rfl⟩) ≫
        (x.val (op j)).i.app ⟨j, le_rfl⟩ =
      (x.val (op i)).i.app ⟨i, le_rfl⟩ ≫
        (eqToHom (totalCompareObj x (leOfHom f)) ≫
          (x.val (op j)).Z.map (homOfLE (leOfHom f) :
            (⟨i, leOfHom f⟩ : Set.Iic j) ⟶ ⟨j, le_rfl⟩))
    rw [(x.val (op j)).i.naturality
      (homOfLE (leOfHom f) : (⟨i, leOfHom f⟩ : Set.Iic j) ⟶ ⟨j, le_rfl⟩),
      total_stage_i_app x (leOfHom f)]
    cat_disch

omit [OrderBot J] [SuccOrder J] [WellFoundedLT J] [HasColimitsOfSize.{w, w} C]
  [HasPushouts C] [HasFactorization I J'] in
/-- The second natural transformation determined by a global section. -/
noncomputable abbrev totalP (x : (factorizationPresheaf φ).sections) : totalZ x ⟶ Y where
  app j := (x.val (op j)).p.app ⟨j, le_rfl⟩
  naturality {i j} f := by
    change (eqToHom (totalCompareObj x (leOfHom f)) ≫
        (x.val (op j)).Z.map (homOfLE (leOfHom f) :
          (⟨i, leOfHom f⟩ : Set.Iic j) ⟶ ⟨j, le_rfl⟩)) ≫
        (x.val (op j)).p.app ⟨j, le_rfl⟩ =
      (x.val (op i)).p.app ⟨i, le_rfl⟩ ≫
        (subsetDiagram Y (Set.Iic j)).map
          (homOfLE (leOfHom f) : (⟨i, leOfHom f⟩ : Set.Iic j) ⟶ ⟨j, le_rfl⟩)
    rw [Category.assoc, (x.val (op j)).p.naturality
      (homOfLE (leOfHom f) : (⟨i, leOfHom f⟩ : Set.Iic j) ⟶ ⟨j, le_rfl⟩),
      total_stage_p_app x (leOfHom f)]
    cat_disch

omit [OrderBot J] [SuccOrder J] [WellFoundedLT J] [HasColimitsOfSize.{w, w} C]
  [HasPushouts C] [HasFactorization I J'] in
/-- The two global maps form a factorization. -/
lemma totalI_comp_totalP (x : (factorizationPresheaf φ).sections) : totalI x ≫ totalP x = φ := by
  apply NatTrans.ext
  funext j
  exact fac_app (x.val (op j)) ⟨j, le_rfl⟩


omit [OrderBot J] [SuccOrder J] [WellFoundedLT J] [HasColimitsOfSize.{w, w} C]
  [HasPushouts C] [HasFactorization I J'] in
/-- Restricting the global intermediate diagram to a strict prefix agrees with its glued prefix. -/
lemma restriction_totalZ (x : (factorizationPresheaf φ).sections) (j : J) :
    restriction (totalZ x) j = (prefixFactorization x j).Z := by
  rfl

omit [OrderBot J] [SuccOrder J] [WellFoundedLT J] [HasColimitsOfSize.{w, w} C]
  [HasPushouts C] [HasFactorization I J'] in
/-- Restricting the first global map agrees with the first map of its glued prefix. -/
lemma restrictionMap_totalI (x : (factorizationPresheaf φ).sections) (j : J) :
    restrictionMap (totalI x) j = (prefixFactorization x j).i := by
  rfl


omit [OrderBot J] [SuccOrder J] [WellFoundedLT J] in
/-- Comparison between the appended intermediate object and the corresponding global stage. -/
noncomputable abbrev totalStageIso (x : (factorizationPresheaf φ).sections) (j : J)
    (hf : MapFactorizationData I J' (corner (prefixFactorization x j)))
    (hx : x.val (op j) = (prefixFactorization x j).extend hf) :
    (ofCocone (newCocone (prefixFactorization x j) hf)).obj ⟨j, le_rfl⟩ ≅
      (totalZ x).obj j :=
  eqToIso (congrArg (fun e : FactorizationOn φ (Set.Iic j) ↦ e.Z.obj ⟨j, le_rfl⟩) hx).symm

omit [OrderBot J] [SuccOrder J] [WellFoundedLT J] in
/-- The strict-latching corner of the first global map at one stage. -/
noncomputable def totalCorner (x : (factorizationPresheaf φ).sections) (j : J)
    (hf : MapFactorizationData I J' (corner (prefixFactorization x j)))
    (hx : x.val (op j) = (prefixFactorization x j).extend hf) :
    pushout (latchingMap X j) (colimMap (restrictionMap (totalI x) j)) ⟶
      (totalZ x).obj j :=
  (hf.i ≫ (ofCoconeObjIsoPt (newCocone (prefixFactorization x j) hf)).inv) ≫
    (totalStageIso x j hf hx).hom

omit [OrderBot J] [SuccOrder J] [WellFoundedLT J] [HasFactorization I J'] in
@[reassoc (attr := simp)]
lemma inl_totalCorner (x : (factorizationPresheaf φ).sections) (j : J)
    (hf : MapFactorizationData I J' (corner (prefixFactorization x j)))
    (hx : x.val (op j) = (prefixFactorization x j).extend hf) :
    pushout.inl (latchingMap X j) (colimMap (restrictionMap (totalI x) j)) ≫
      totalCorner x j hf hx = (totalI x).app j := by
  let i' : pushout (latchingMap X j) (colimMap (restrictionMap (totalI x) j)) ⟶
    hf.Z := hf.i
  -- `totalCorner` is defined with first leg `i'`.
  change pushout.inl (latchingMap X j) (colimMap (restrictionMap (totalI x) j)) ≫
    ((i' ≫ (ofCoconeObjIsoPt (newCocone (prefixFactorization x j) hf)).inv) ≫
      (totalStageIso x j hf hx).hom) = _
  change _ = (x.val (op j)).i.app ⟨j, le_rfl⟩
  rw [congr_i_app hx]
  change _ = (extendI (prefixFactorization x j) hf).app ⟨j, le_rfl⟩ ≫ _
  rw [extendI_app_top]
  change _ = (((pushout.inl (latchingMap X j)
    (colimMap (restrictionMap (totalI x) j)) ≫ i') ≫
    (ofCoconeObjIsoPt (newCocone (prefixFactorization x j) hf)).inv) ≫ _)
  simp only [totalStageIso, eqToIso, ← Category.assoc]

omit [OrderBot J] [SuccOrder J] [WellFoundedLT J] [HasFactorization I J'] in
@[reassoc (attr := simp)]
lemma inr_totalCorner (x : (factorizationPresheaf φ).sections) (j : J)
    (hf : MapFactorizationData I J' (corner (prefixFactorization x j)))
    (hx : x.val (op j) = (prefixFactorization x j).extend hf) :
    pushout.inr (latchingMap X j) (colimMap (restrictionMap (totalI x) j)) ≫
      totalCorner x j hf hx = latchingMap (totalZ x) j := by
  let i' : pushout (latchingMap X j) (colimMap (restrictionMap (totalI x) j)) ⟶
    hf.Z := hf.i
  -- `totalCorner` is defined with first leg `i'`.
  change pushout.inr (latchingMap X j) (colimMap (restrictionMap (totalI x) j)) ≫
    ((i' ≫ (ofCoconeObjIsoPt (newCocone (prefixFactorization x j) hf)).inv) ≫
      (totalStageIso x j hf hx).hom) = _
  apply colimit.hom_ext
  intro s
  rw [colimit_ι_latchingMap]
  -- The global transition map is the appended cocone leg followed by its canonical iso.
  change _ = eqToHom (totalCompareObj x s.property.le) ≫ _
  rw [congr_Z_map hx]
  simp only [totalStageIso, eqToIso, ← Category.assoc]
  simp only [newCocone]
  rw [ofCocone_map_to_top _ _ s.property]
  simp only [ofCoconeObjIso, ofCoconeObjIsoPt, ofCocone.objIso,
    ofCocone.objIsoPt, eqToIso, ← Category.assoc]
  apply eq_of_heq
  apply (comp_eqToHom_heq_iff _ _ _).2
  apply (comp_eqToHom_heq_iff _ _ _).2
  conv_rhs => rw [Category.assoc]
  conv_rhs => rw [Category.assoc]
  apply (heq_eqToHom_comp_iff _ _ _).2
  apply (heq_eqToHom_comp_iff _ _ _).2
  apply (heq_comp_eqToHom_iff _ _ _).2
  apply (heq_eqToHom_comp_iff _ _ _).2
  apply (heq_comp_eqToHom_iff _ _ _).2
  rfl

omit [OrderBot J] [SuccOrder J] [WellFoundedLT J] [HasFactorization I J'] in
/-- The stage corner is the strict-interval relative latching map. -/
lemma totalCorner_eq_relativeLatchingMap (x : (factorizationPresheaf φ).sections) (j : J)
    (hf : MapFactorizationData I J' (corner (prefixFactorization x j)))
    (hx : x.val (op j) = (prefixFactorization x j).extend hf) :
    totalCorner x j hf hx = relativeLatchingMap (totalI x) j := by
  apply pushout.hom_ext
  · rw [inl_totalCorner, pushout_inl_relativeLatchingMap]
  · rw [inr_totalCorner, pushout_inr_relativeLatchingMap]

/-- The first map of the recursive global factorization is in the Reedy left class. -/
lemma totalI_reedyLeft [I.RespectsIso] : reedyLeft (⊤ : MorphismProperty J) I
    (totalI (transfiniteSection (φ := φ) (I := I) (J' := J'))) := by
  rw [reedyLeft_iff_iio_relativeLatchingMap]
  intro j
  obtain ⟨hf, hx⟩ := transfiniteSection_eq_prefixFactorization_extend
    (φ := φ) (I := I) (J' := J') j
  rw [← totalCorner_eq_relativeLatchingMap _ _ hf hx]
  dsimp only [totalCorner]
  apply (I.cancel_right_of_respectsIso _ _).2
  apply (I.cancel_right_of_respectsIso _ _).2
  exact hf.hi

/-- The second map of the recursive global factorization is levelwise in `J'`. -/
lemma totalP_mem [J'.RespectsIso] (j : J) : J'
    ((totalP (transfiniteSection (φ := φ) (I := I) (J' := J'))).app j) := by
  obtain ⟨hf, hx⟩ := transfiniteSection_eq_prefixFactorization_extend (φ := φ) (I := I) (J' := J') j
  change J' (((transfiniteSection (φ := φ) (I := I) (J' := J')).val (op j)).p.app
    ⟨j, le_rfl⟩)
  rw [hx]
  -- Expose `extendP`, which is the second map supplied by `FactorizationOn.extend`.
  change J' ((extendP (prefixFactorization (transfiniteSection (φ := φ) (I := I) (J' := J')) j)
    hf).app ⟨j, le_rfl⟩)
  rw [extendP_app_top]
  exact (J'.cancel_left_of_respectsIso _ _).2 hf.hp

/-- The named factorization obtained by transfinite recursion. -/
noncomputable def recursiveFactorization [I.RespectsIso] [J'.RespectsIso] :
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


end HomotopicalAlgebra.Projective.WellOrder.FactorizationOn
