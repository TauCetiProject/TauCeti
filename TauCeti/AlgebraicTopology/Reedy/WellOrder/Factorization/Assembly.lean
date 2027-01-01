/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Reedy.WellOrder.Factorization.Recursion

/-!
# Assembling recursive factorizations on a well-order

Let `φ` be a map of diagrams on a nonempty well-order `J`. The compatible family of factorizations
of `φ` on the closed initial intervals of `J`, constructed in `Factorization/Recursion.lean`, glues
to a factorization on the whole order. Its stage equations show that every relative latching map of
the left factor is in `I` and that the right factor is levelwise in `J'`. This gives the main
result,
`CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.hasFactorization_reedyLeft_of_orderBot`.

The declarations in `CategoryTheory.MorphismProperty.WellOrder` are auxiliary API for
the Reedy factorization and lifting constructions; no model structure is assumed.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite

universe w v u

namespace CategoryTheory.MorphismProperty.WellOrder.FactorizationOn

open SmallObject SuccStruct

variable {J : Type w} [LinearOrder J]
  {C : Type u} [Category.{v} C]
  [∀ j : J, HasColimitsOfShape (latchingIndex (⊤ : MorphismProperty J) j).FullSubcategory C]
  [HasPushouts C]
  {X Y : J ⥤ C} {φ : X ⟶ Y} {I J' : MorphismProperty C}

/-- The factorization on the whole order glued from a section. -/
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

omit [∀ j : J, HasColimitsOfShape (latchingIndex (⊤ : MorphismProperty J) j).FullSubcategory C]
  [HasPushouts C] in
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
      (Set.iicTopIioEquiv j).symm.equivalence.functor)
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

omit [∀ j : J, HasColimitsOfShape (latchingIndex (⊤ : MorphismProperty J) j).FullSubcategory C]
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
  -- The left side computes to the first map of `d` at `e.inverse.obj u`.
  exact ((Iso.eq_comp_inv _).1 ht).symm

omit [HasPushouts C] in
/-- The comparisons commute with the latching maps induced by the first factor. -/
private lemma iicTopLatchingObjIso_hom_latchingObjMap_totalI
    (x : (factorizationPresheaf φ).sections) (j : J) :
    (iicTopLatchingObjIso X j).hom ≫ latchingObjMap (⊤ : MorphismProperty J) j (totalI x) =
      latchingObjMap (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩
        (topI (prefixFactorization x j)) ≫ (totalTargetLatchingObjIso x j).hom := by
  refine colimit.hom_ext fun u ↦ ?_
  rw [ι_iicTopLatchingObjIso_hom_assoc, MorphismProperty.ι_latchingObjMap_assoc,
    ι_totalTargetLatchingObjIso_hom]
  -- The two index categories have the same sources: `latchingDiagram` computes on `u`.
  refine (MorphismProperty.ι_latchingObjMap (⊤ : MorphismProperty J) j (totalI x) _).trans ?_
  rw [totalI_app_iicTop x j u]
  exact Category.assoc _ _ _

/-- The global pushout also presents the interval stage's relative-latching span. -/
private lemma isPushout_totalStage (x : (factorizationPresheaf φ).sections) (j : J) :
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
    (by simp)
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
  (((isPushout_totalStage x j).isoPushout.hom ≫ hf.i) ≫
    (ofCoconeObjIsoPt (newCocone (prefixFactorization x j) hf)).inv) ≫
      (totalStageIso x j hf hx).hom

@[reassoc (attr := simp)]
private lemma inl_totalCorner (x : (factorizationPresheaf φ).sections) (j : J)
    (hf : MapFactorizationData I J' (corner (prefixFactorization x j)))
    (hx : x.val (Opposite.op j) = FactorizationOn.extend (prefixFactorization x j) hf) :
    pushout.inl (MorphismProperty.latchingMap (⊤ : MorphismProperty J) X j)
      (latchingObjMap (⊤ : MorphismProperty J) j (totalI x)) ≫
        totalCorner x j hf hx = (totalI x).app j := by
  simp only [totalCorner, Category.assoc, IsPushout.inl_isoPushout_hom_assoc]
  -- Unfold `totalI` to the first component of the stage `j`.
  change _ = (x.val (Opposite.op j)).ι.app ⟨j, le_rfl⟩
  rw [Factorisation.congr_ι_app hx]
  -- Unfold `totalStageIso` and the top component of `extendI`.
  change _ = (extendI (prefixFactorization x j) hf).app ⟨j, le_rfl⟩ ≫ _
  rw [extendI_app_top]
  simp only [totalStageIso, eqToIso, ← Category.assoc]

omit [HasPushouts C] in
/-- The legs of the latching object of an interval stage are the legs of the global latching
object. -/
private lemma latchingCocone_ι_app_comp_totalTargetLatchingObjIso_hom
    (x : (factorizationPresheaf φ).sections) (j : J) (s : Set.Iio j) :
    (latchingCocone (targetCocone (prefixFactorization x j))).ι.app s ≫
        (totalTargetLatchingObjIso x j).hom =
      colimit.ι (latchingDiagram (⊤ : MorphismProperty J) j ⋙ totalZ x)
        ((latchingIndexIioEquivalence j).functor.obj s) :=
  -- The leg at `s` unfolds to the inverse of the isomorphism in `ι_totalTargetLatchingObjIso_hom`,
  -- followed by the leg of the latching object.
  (Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2 (ι_totalTargetLatchingObjIso_hom x j
    ((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).functor.obj
      (Set.iicTopIioEquiv j s))))

@[reassoc (attr := simp)]
private lemma inr_totalCorner (x : (factorizationPresheaf φ).sections) (j : J)
    (hf : MapFactorizationData I J' (corner (prefixFactorization x j)))
    (hx : x.val (Opposite.op j) = FactorizationOn.extend (prefixFactorization x j) hf) :
    pushout.inr (MorphismProperty.latchingMap (⊤ : MorphismProperty J) X j)
      (latchingObjMap (⊤ : MorphismProperty J) j (totalI x)) ≫
        totalCorner x j hf hx =
      MorphismProperty.latchingMap (⊤ : MorphismProperty J) (totalZ x) j := by
  rw [← cancel_epi (totalTargetLatchingObjIso x j).hom]
  refine latchingCocone_hom_ext fun s ↦ ?_
  have hp := (isPushout_totalStage x j).inr_isoPushout_hom
  simp only [Category.assoc] at hp
  -- The left side is the leg of `newCocone` at `s`.
  have hl : (latchingCocone (targetCocone (prefixFactorization x j))).ι.app s ≫
      (totalTargetLatchingObjIso x j).hom ≫
        pushout.inr (MorphismProperty.latchingMap (⊤ : MorphismProperty J) X j)
          (latchingObjMap (⊤ : MorphismProperty J) j (totalI x)) ≫ totalCorner x j hf hx =
      (newCocone (prefixFactorization x j) hf).ι.app s ≫
        (ofCoconeObjIsoPt (newCocone (prefixFactorization x j) hf)).inv ≫
          (totalStageIso x j hf hx).hom := by
    simp only [totalCorner, newCocone_ι_app, Category.assoc, reassoc_of% hp]
  -- The right side is the transition map of the glued diagram.
  have hr : (latchingCocone (targetCocone (prefixFactorization x j))).ι.app s ≫
      (totalTargetLatchingObjIso x j).hom ≫
        MorphismProperty.latchingMap (⊤ : MorphismProperty J) (totalZ x) j =
      (totalZ x).map (homOfLE s.property.le) := by
    rw [← Category.assoc, latchingCocone_ι_app_comp_totalTargetLatchingObjIso_hom]
    exact MorphismProperty.ι_latchingMap _ _ _ _
  -- On the stage `j`, this transition map is the one of `ofCocone` into the last vertex.
  have ht := (Iso.inv_comp_eq _).2
    (ofCocone_map_to_top (newCocone (prefixFactorization x j) hf) s.val s.property)
  rw [hl, hr, glue_mid_map, Functor.congr_hom (congrArg Factorisation.mid hx),
    ← reassoc_of% ht]
  simp only [ofCoconeObjIso, ofCocone.objIso, totalStageIso, eqToIso.hom,
    eqToHom_trans_assoc]
  rfl

section RecursiveAssembly

variable [HasFactorization I J'] [OrderBot J] [SuccOrder J] [WellFoundedLT J]

/-- The first map of the recursive global factorization is in the Reedy left class. -/
private lemma totalI_reedyLeft [I.RespectsIso] : reedyLeft (⊤ : MorphismProperty J) I
    (totalI (transfiniteSection (φ := φ) (I := I) (J' := J'))) := by
  rw [reedyLeft_iff]
  intro j
  obtain ⟨hf, hx⟩ := (extendsPrefix_iff _ _).1
    (extendsPrefix_transfiniteSection (φ := φ) (I := I) (J' := J') j)
  rw [← eq_relativeLatchingMap (inl_totalCorner _ _ hf hx) (inr_totalCorner _ _ hf hx)]
  dsimp only [totalCorner]
  apply (I.cancel_right_of_respectsIso _ _).2
  apply (I.cancel_right_of_respectsIso _ _).2
  apply (I.cancel_left_of_respectsIso _ _).2
  exact hf.hi

/-- The second map of the recursive global factorization is levelwise in `J'`. -/
private lemma totalP_mem [J'.RespectsIso] (j : J) : J'
    ((totalP (transfiniteSection (φ := φ) (I := I) (J' := J'))).app j) := by
  obtain ⟨hf, hx⟩ := (extendsPrefix_iff _ _).1
    (extendsPrefix_transfiniteSection (φ := φ) (I := I) (J' := J') j)
  -- Unfold `totalP` to expose the recursive second component.
  change J' (((transfiniteSection (φ := φ) (I := I) (J' := J')).val (Opposite.op j)).π.app
    ⟨j, le_rfl⟩)
  rw [hx]
  let d := prefixFactorization (transfiniteSection (φ := φ) (I := I) (J' := J')) j
  -- Unfold `FactorizationOn.extend` to expose `extendP`.
  change J' ((extendP d hf).app ⟨j, le_rfl⟩)
  rw [extendP_app_top]
  -- The point of `targetCocone d` is `Y.obj j`; state the last isomorphism with the point itself.
  have h : J' (hf.p ≫ (ofCoconeObjIsoPt (targetCocone d)).hom) :=
    (J'.cancel_right_of_respectsIso _ _).2 hf.hp
  exact (J'.cancel_left_of_respectsIso _ _).2 h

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
lemma hasFactorization_reedyLeft_of_orderBot [I.RespectsIso] [J'.RespectsIso] :
    HasFactorization (reedyLeft (⊤ : MorphismProperty J) I) (J'.functorCategory J) where
  nonempty_mapFactorizationData _ := ⟨recursiveFactorization⟩

end RecursiveAssembly

end FactorizationOn

end CategoryTheory.MorphismProperty.WellOrder
