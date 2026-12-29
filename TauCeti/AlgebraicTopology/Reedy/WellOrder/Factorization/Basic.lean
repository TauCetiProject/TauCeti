/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Reedy.WellOrder.Interval

/-!
# Factorizations on initial intervals of a well-order

A factorization on a subset consists of an intermediate diagram and two natural
transformations with the prescribed composite. One extension step forms the pushout
of the previous intermediate latching object and the new source object, factors its
corner, and appends the result. The explicit corner factorization is retained.
The declarations in `CategoryTheory.MorphismProperty.WellOrder` are auxiliary API for
the Reedy factorization and lifting constructions; no model structure is assumed.
-/

public section

open CategoryTheory Limits MorphismProperty

universe w v u

namespace CategoryTheory.MorphismProperty.WellOrder

open SmallObject SuccStruct

variable {J : Type w} [LinearOrder J] {C : Type u} [Category.{v} C]

/-- Restrict a diagram to a subset of its index type. -/
abbrev subsetDiagram (X : J ⥤ C) (s : Set J) : s ⥤ C :=
  s.subtypeVal_monotone.functor ⋙ X

private lemma subsetDiagram_map (X : J ⥤ C) (s : Set J) {a b : s} (f : a ⟶ b) :
    (subsetDiagram X s).map f = X.map (homOfLE (leOfHom f)) := by
  apply congrArg (fun q ↦ X.map q)
  exact Subsingleton.elim _ _

/-- Restrict a natural transformation to a subset of its index type. -/
abbrev subsetMap {X Y : J ⥤ C} (φ : X ⟶ Y) (s : Set J) :
    subsetDiagram X s ⟶ subsetDiagram Y s :=
  Functor.whiskerLeft _ φ

/-- A two-stage factorization of a natural transformation on a subset. -/
@[ext]
structure FactorizationOn {X Y : J ⥤ C} (φ : X ⟶ Y) (s : Set J) where
  /-- The intermediate diagram. -/
  Z : s ⥤ C
  /-- The first factor. -/
  i : subsetDiagram X s ⟶ Z
  /-- The second factor. -/
  p : Z ⟶ subsetDiagram Y s
  /-- The composite of the two factors is `φ`. -/
  fac : i ≫ p = subsetMap φ s

namespace FactorizationOn

variable {X Y : J ⥤ C} {φ : X ⟶ Y} {j : J}

/-- The factorization equation at one index. -/
lemma fac_app (d : FactorizationOn φ s) (a : s) :
    d.i.app a ≫ d.p.app a = φ.app a.val := by
  exact congr_app d.fac a

/-- The cocone over the previous intermediate diagram with point `Y.obj j`. -/
-- The extension statements need the point of this cocone to compute to `Y.obj j`.
@[expose]
def targetCocone (d : FactorizationOn φ (Set.Iio j)) : Cocone d.Z where
  pt := Y.obj j
  ι :=
    { app s := d.p.app s ≫ Y.map (homOfLE s.property.le)
      naturality s s' f := by
        dsimp
        rw [← Category.assoc, d.p.naturality]
        simp only [Category.comp_id, subsetDiagram_map]
        rw [Category.assoc, ← Y.map_comp]
        rfl }

/-- A strict lower element regarded as an element below the top of `Set.Iic j`. -/
-- The appended cocone statement computes its strict-prefix indices through this function.
@[expose]
def topIio (s : J) (hs : s < j) : Set.Iio (⟨j, le_rfl⟩ : Set.Iic j) :=
  ⟨⟨s, hs.le⟩, hs⟩

/-- The first factor of a strict-prefix factorization, extended to the top of `Set.Iic j`. -/
noncomputable def topI (d : FactorizationOn φ (Set.Iio j)) :
    iicDiagram X j ⟶ ofCocone (targetCocone d) :=
  toLast d.i (targetCocone d) (φ.app j) (by
    intro s hs
    -- Unfold `ToLast.Compatible` and the cocone legs of `targetCocone`.
    change X.map (homOfLE hs.le) ≫ φ.app j = d.i.app ⟨s, hs⟩ ≫
      (d.p.app ⟨s, hs⟩ ≫ Y.map (homOfLE hs.le))
    rw [← Category.assoc, fac_app]
    exact φ.naturality (homOfLE hs.le))

/-- The first extended factor at a stage below the new top. -/
@[simp]
lemma topI_app_of_lt (d : FactorizationOn φ (Set.Iio j)) (s : J) (hs : s < j) :
    (topI d).app ⟨s, hs.le⟩ = d.i.app ⟨s, hs⟩ ≫
      (ofCoconeObjIso (targetCocone d) s hs).inv :=
  toLast_app_of_lt d.i (targetCocone d) (φ.app j) _ s hs

/-- The first extended factor at the new top. -/
@[simp]
lemma topI_app_top (d : FactorizationOn φ (Set.Iio j)) :
    (topI d).app ⟨j, le_rfl⟩ =
      φ.app j ≫ (ofCoconeObjIsoPt (targetCocone d)).inv :=
  toLast_app_top _ _ _ _

section LatchingColimits

variable [HasColimitsOfShape (latchingIndex (⊤ : MorphismProperty (Set.Iic j))
  (⟨j, le_rfl⟩ : Set.Iic j)).FullSubcategory C] [HasPushouts C]

/-- The relative-latching corner at the top of `Set.Iic j`. -/
noncomputable def corner (d : FactorizationOn φ (Set.Iio j))
 :
    relativeLatchingObj (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ (topI d) ⟶
      (ofCocone (targetCocone d)).obj ⟨j, le_rfl⟩ :=
  MorphismProperty.relativeLatchingMap ⊤ ⟨j, le_rfl⟩ (topI d)

@[simp, reassoc]
private lemma pushout_inl_corner (d : FactorizationOn φ (Set.Iio j)) :
    pushout.inl (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))
      (iicDiagram X j) ⟨j, le_rfl⟩) (latchingObjMap ⊤ ⟨j, le_rfl⟩ (topI d)) ≫
        corner d = (topI d).app ⟨j, le_rfl⟩ := by
  exact MorphismProperty.inl_relativeLatchingMap (⊤ : MorphismProperty (Set.Iic j))
    ⟨j, le_rfl⟩ (topI d)

@[simp, reassoc]
private lemma pushout_inr_corner (d : FactorizationOn φ (Set.Iio j)) :
    pushout.inr (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))
      (iicDiagram X j) ⟨j, le_rfl⟩) (latchingObjMap ⊤ ⟨j, le_rfl⟩ (topI d)) ≫
        corner d = MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))
          (ofCocone (targetCocone d)) ⟨j, le_rfl⟩ := by
  exact MorphismProperty.inr_relativeLatchingMap (⊤ : MorphismProperty (Set.Iic j))
    ⟨j, le_rfl⟩ (topI d)

/-- The cocone appended after factoring the corner. -/
-- The extension statements need the point of this cocone to compute to the factorization object.
@[expose, implicit_reducible]
noncomputable def newCocone (d : FactorizationOn φ (Set.Iio j))
    (hf : MapFactorizationData I J' (corner d)) : Cocone d.Z where
  pt := hf.Z
  ι :=
    { app s := (ofCoconeObjIso (targetCocone d) s.val s.property).inv ≫
        colimit.ι (latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙
          ofCocone (targetCocone d))
          ((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).functor.obj
            (topIio s.val s.property)) ≫
        pushout.inr (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))
          (iicDiagram X j) ⟨j, le_rfl⟩) (latchingObjMap ⊤ ⟨j, le_rfl⟩ (topI d)) ≫ hf.i
      naturality s s' f := by
        dsimp
        rw [Subsingleton.elim f (homOfLE (leOfHom f))]
        slice_lhs 1 2 => rw [← ofCoconeObjIso_inv_naturality]
        let g := (latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).functor.map
          (homOfLE (leOfHom f) : topIio s.val s.property ⟶ topIio s'.val s'.property)
        have w := colimit.w_assoc (latchingDiagram (⊤ : MorphismProperty (Set.Iic j))
          ⟨j, le_rfl⟩ ⋙ ofCocone (targetCocone d)) g
          (pushout.inr (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))
            (iicDiagram X j) ⟨j, le_rfl⟩) (latchingObjMap ⊤ ⟨j, le_rfl⟩ (topI d)) ≫ hf.i)
        have h := congrArg (fun q ↦ (ofCoconeObjIso (targetCocone d)
          s.val s.property).inv ≫ q) w
        -- Compute the composite latching diagram on the chosen index map.
        have hm : (latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙
          ofCocone (targetCocone d)).map g = (ofCocone (targetCocone d)).map
            (homOfLE (leOfHom f)) := rfl
        simp only [hm] at h
        convert h using 1 <;> simp only [Category.assoc, Category.comp_id] <;> rfl }

/-- A strict-prefix `newCocone` leg is the corresponding corner leg. -/
lemma newCocone_ι_app_heq (d : FactorizationOn φ (Set.Iio j))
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
    -- Both strict-prefix indices have the same underlying value.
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

/-- Compatibility of the first map with the appended cocone. -/
private lemma compatible_i (d : FactorizationOn φ (Set.Iio j))
    (hf : MapFactorizationData I J' (corner d)) :
    ToLast.Compatible d.i (newCocone d hf)
      (pushout.inl (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))
        (iicDiagram X j) ⟨j, le_rfl⟩) (latchingObjMap ⊤ ⟨j, le_rfl⟩ (topI d)) ≫ hf.i) := by
  intro s hs
  let u := (latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).functor.obj
    (topIio s hs)
  -- Unfold `ToLast.Compatible` and the map of `iicDiagram`.
  change (iicDiagram X j).map u.obj.hom ≫ _ = _
  rw [← MorphismProperty.ι_latchingMap (W := ⊤) (X := iicDiagram X j) (j := ⟨j, le_rfl⟩) u]
  slice_lhs 2 3 => rw [pushout.condition]
  slice_lhs 1 2 => rw [MorphismProperty.ι_latchingObjMap]
  have ht : (topI d).app u.obj.left = d.i.app ⟨s, hs⟩ ≫
    (ofCoconeObjIso (targetCocone d) s hs).inv :=
    topI_app_of_lt d s hs
  dsimp [newCocone]
  dsimp [u]
  rw [ht]
  dsimp [latchingIndexIioEquivalence, latchingIndexIioFunctor, topIio]
  simp only [Category.assoc]

/-- The second corner leg computes the old second factor at every earlier stage. -/
private lemma inr_corner_comp (d : FactorizationOn φ (Set.Iio j))
 (s : J) (hs : s < j) :
    (ofCoconeObjIso (targetCocone d) s hs).inv ≫
      colimit.ι (latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙
        ofCocone (targetCocone d))
        ((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).functor.obj
          (topIio s hs)) ≫
      pushout.inr (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))
        (iicDiagram X j) ⟨j, le_rfl⟩) (latchingObjMap ⊤ ⟨j, le_rfl⟩ (topI d)) ≫
      corner d ≫ (ofCoconeObjIsoPt (targetCocone d)).hom =
    (targetCocone d).ι.app ⟨s, hs⟩ := by
  dsimp [latchingIndexIioEquivalence, latchingIndexIioFunctor, topIio]
  simp only [pushout_inr_corner_assoc, MorphismProperty.ι_latchingMap_assoc]
  -- Unfold `ofCocone` and `targetCocone` in the map to the last vertex.
  change (ofCoconeObjIso (targetCocone d) s hs).inv ≫
    (ofCocone (targetCocone d)).map (homOfLE hs.le) ≫
      (ofCoconeObjIsoPt (targetCocone d)).hom = _
  rw [ofCocone_map_to_top (targetCocone d) s hs]
  simp [Category.assoc]

/-- Compatibility of the second map with the appended cocone. -/
private lemma compatible_p (d : FactorizationOn φ (Set.Iio j))
    (hf : MapFactorizationData I J' (corner d)) :
    FromLast.Compatible d.p (newCocone d hf)
      (hf.p ≫ (ofCoconeObjIsoPt (targetCocone d)).hom) := by
  intro s hs
  dsimp only [newCocone]
  have h := congrArg (fun q ↦ (ofCoconeObjIso (targetCocone d) s hs).inv ≫
    colimit.ι (latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙
      ofCocone (targetCocone d))
      ((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).functor.obj
        (topIio s hs)) ≫
      pushout.inr (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))
        (iicDiagram X j) ⟨j, le_rfl⟩) (latchingObjMap ⊤ ⟨j, le_rfl⟩ (topI d)) ≫ q ≫
      (ofCoconeObjIsoPt (targetCocone d)).hom) hf.fac
  apply Eq.trans ?_ (inr_corner_comp d s hs)
  dsimp [latchingIndexIioEquivalence, latchingIndexIioFunctor, topIio] at h ⊢
  simp only [Category.assoc] at h ⊢
  dsimp [ofCoconeObjIso, ofCocone.objIso] at h ⊢
  exact h


/-- The first natural transformation in an extension. -/
noncomputable def extendI (d : FactorizationOn φ (Set.Iio j))
    (hf : MapFactorizationData I J' (corner d)) :=
  toLast d.i (newCocone d hf)
    (pushout.inl (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))
      (iicDiagram X j) ⟨j, le_rfl⟩) (latchingObjMap ⊤ ⟨j, le_rfl⟩ (topI d)) ≫ hf.i)
    (compatible_i d hf)

/-- The second natural transformation in an extension. -/
noncomputable def extendP (d : FactorizationOn φ (Set.Iio j))
    (hf : MapFactorizationData I J' (corner d)) :=
  fromLast d.p (newCocone d hf)
    (hf.p ≫ (ofCoconeObjIsoPt (targetCocone d)).hom) (compatible_p d hf)

/-- The first extended factor below the new stage. -/
lemma extendI_app_of_lt (d : FactorizationOn φ (Set.Iio j))
    (hf : MapFactorizationData I J' (corner d)) (s : J) (hs : s < j) :
    (extendI d hf).app ⟨s, hs.le⟩ = d.i.app ⟨s, hs⟩ ≫
      (ofCoconeObjIso (newCocone d hf) s hs).inv :=
  toLast_app_of_lt _ _ _ _ _ _

/-- The second extended factor below the new stage. -/
lemma extendP_app_of_lt (d : FactorizationOn φ (Set.Iio j))
    (hf : MapFactorizationData I J' (corner d)) (s : J) (hs : s < j) :
    (extendP d hf).app ⟨s, hs.le⟩ = (ofCoconeObjIso (newCocone d hf) s hs).hom ≫
      d.p.app ⟨s, hs⟩ :=
  fromLast_app_of_lt _ _ _ _ _ _

/-- The first extended factor at the new stage. -/
lemma extendI_app_top (d : FactorizationOn φ (Set.Iio j))
    (hf : MapFactorizationData I J' (corner d)) :
    (extendI d hf).app ⟨j, by simp⟩ =
      (pushout.inl (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))
        (iicDiagram X j) ⟨j, le_rfl⟩) (latchingObjMap ⊤ ⟨j, le_rfl⟩ (topI d)) ≫ hf.i) ≫
        (ofCoconeObjIsoPt (newCocone d hf)).inv :=
  toLast_app_top _ _ _ _

/-- The second extended factor at the new stage. -/
lemma extendP_app_top (d : FactorizationOn φ (Set.Iio j))
    (hf : MapFactorizationData I J' (corner d)) :
    (extendP d hf).app ⟨j, by simp⟩ = (ofCoconeObjIsoPt (newCocone d hf)).hom ≫
      (hf.p ≫ (ofCoconeObjIsoPt (targetCocone d)).hom) :=
  fromLast_app_top _ _ _ _

/-- Add the stage `j` using a chosen factorization of its corner. -/
noncomputable abbrev extend (d : FactorizationOn φ (Set.Iio j))
    (hf : MapFactorizationData I J' (corner d)) : FactorizationOn φ (Set.Iic j) where
  Z := ofCocone (newCocone d hf)
  i := extendI d hf
  p := extendP d hf
  fac := by
    ext ⟨s, hs⟩
    by_cases h : s < j
    · rw [NatTrans.comp_app, extendI_app_of_lt d hf s h, extendP_app_of_lt d hf s h]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      exact fac_app d ⟨s, h⟩
    · obtain rfl : s = j := le_antisymm hs (by simpa using h)
      rw [NatTrans.comp_app, extendI_app_top d hf, extendP_app_top d hf]
      calc
        _ = (pushout.inl (MorphismProperty.latchingMap
            (⊤ : MorphismProperty (Set.Iic s)) (iicDiagram X s) ⟨s, le_rfl⟩)
            (latchingObjMap ⊤ ⟨s, le_rfl⟩ (topI d)) ≫ hf.i) ≫
          ((ofCoconeObjIsoPt (newCocone d hf)).inv ≫
            (ofCoconeObjIsoPt (newCocone d hf)).hom ≫ hf.p ≫
              (ofCoconeObjIsoPt (targetCocone d)).hom) := by
            exact Category.assoc _ _ _
        _ = (pushout.inl (MorphismProperty.latchingMap
            (⊤ : MorphismProperty (Set.Iic s)) (iicDiagram X s) ⟨s, le_rfl⟩)
            (latchingObjMap ⊤ ⟨s, le_rfl⟩ (topI d)) ≫ hf.i) ≫
          (hf.p ≫ (ofCoconeObjIsoPt (targetCocone d)).hom) := by
            rw [Iso.inv_hom_id_assoc]
        _ = (pushout.inl (MorphismProperty.latchingMap
            (⊤ : MorphismProperty (Set.Iic s)) (iicDiagram X s) ⟨s, le_rfl⟩)
            (latchingObjMap ⊤ ⟨s, le_rfl⟩ (topI d)) ≫ (hf.i ≫ hf.p)) ≫
              (ofCoconeObjIsoPt (targetCocone d)).hom := by
            simp only [Category.assoc]
        _ = (pushout.inl (MorphismProperty.latchingMap
            (⊤ : MorphismProperty (Set.Iic s)) (iicDiagram X s) ⟨s, le_rfl⟩)
            (latchingObjMap ⊤ ⟨s, le_rfl⟩ (topI d)) ≫ corner d) ≫
              (ofCoconeObjIsoPt (targetCocone d)).hom := by rw [hf.fac]
        -- The point of `targetCocone` computes to `Y.obj s`, identifying this map.
        _ = (show X.obj s ⟶ (targetCocone d).pt from φ.app s) := by
          rw [pushout_inl_corner, topI_app_top]
          exact (Category.assoc _ _ _).trans <|
            (congrArg (fun q ↦ φ.app s ≫ q)
              (ofCoconeObjIsoPt (targetCocone d)).inv_hom_id).trans
                (Category.comp_id _)

end LatchingColimits

end FactorizationOn

end CategoryTheory.MorphismProperty.WellOrder
