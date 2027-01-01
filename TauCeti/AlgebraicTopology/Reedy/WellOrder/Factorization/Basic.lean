/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Reedy.WellOrder.Interval
public import TauCeti.CategoryTheory.Category.Factorisation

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

namespace FactorizationOn

variable {X Y : J ⥤ C} {φ : X ⟶ Y} {j : J} {s : Set J}

/-- The cocone over the previous intermediate diagram with point `Y.obj j`. -/
-- The extension statements need the point of this cocone to compute to `Y.obj j`.
@[expose]
def targetCocone (d : Factorisation (subsetMap φ (Set.Iio j))) : Cocone d.mid :=
  (Cocone.precompose d.π).obj (fixedCocone Y j)

/-- The first factor of a strict-prefix factorization, extended to the top of `Set.Iic j`. -/
noncomputable def topI (d : Factorisation (subsetMap φ (Set.Iio j))) :
    subsetDiagram X (Set.Iic j) ⟶ ofCocone (targetCocone d) :=
  toLast d.ι (targetCocone d) (φ.app j) (by
    intro s hs
    -- Unfold `ToLast.Compatible` and the cocone legs of `targetCocone`.
    change X.map (homOfLE hs.le) ≫ φ.app j = d.ι.app ⟨s, hs⟩ ≫
      (d.π.app ⟨s, hs⟩ ≫ Y.map (homOfLE hs.le))
    rw [Factorisation.ι_π_app_assoc]
    exact φ.naturality (homOfLE hs.le))

/-- The first extended factor at a stage below the new top. -/
@[simp]
lemma topI_app_of_lt (d : Factorisation (subsetMap φ (Set.Iio j))) (s : J) (hs : s < j) :
    (topI d).app ⟨s, hs.le⟩ = d.ι.app ⟨s, hs⟩ ≫
      (ofCoconeObjIso (targetCocone d) s hs).inv :=
  toLast_app_of_lt d.ι (targetCocone d) (φ.app j) _ s hs

/-- The first extended factor at the new top. -/
@[simp]
lemma topI_app_top (d : Factorisation (subsetMap φ (Set.Iio j))) :
    (topI d).app ⟨j, le_rfl⟩ =
      φ.app j ≫ (ofCoconeObjIsoPt (targetCocone d)).inv :=
  toLast_app_top _ _ _ _

section LatchingColimits

variable [HasColimitsOfShape (latchingIndex (⊤ : MorphismProperty (Set.Iic j))
  (⟨j, le_rfl⟩ : Set.Iic j)).FullSubcategory C]

/-- For a cocone `c` under a diagram on `Set.Iio j`, the cocone formed by the legs of the latching
object at `j` of the diagram `ofCocone c` on `Set.Iic j`. -/
-- The point of `newCocone`, which extends this cocone, has to compute.
@[expose, implicit_reducible]
noncomputable def latchingCocone {F : Set.Iio j ⥤ C} (c : Cocone F) : Cocone F where
  pt := MorphismProperty.latchingObj (⊤ : MorphismProperty (Set.Iic j)) (ofCocone c) ⟨j, le_rfl⟩
  ι := (restrictionLTOfCoconeIso c).inv ≫
    Functor.whiskerLeft ((Set.iicTopIioEquiv j).equivalence.functor ⋙
        (latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).functor)
      (colimit.cocone (latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙
        ofCocone c)).ι

/-- The legs of `latchingCocone c` followed by the latching map of `ofCocone c` are the legs of
`c`. -/
@[reassoc]
lemma latchingCocone_ι_app_comp_latchingMap {F : Set.Iio j ⥤ C} (c : Cocone F) (s : Set.Iio j) :
    (latchingCocone c).ι.app s ≫ MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))
      (ofCocone c) ⟨j, le_rfl⟩ = c.ι.app s ≫ (ofCoconeObjIsoPt c).inv := by
  have h := (MorphismProperty.ι_latchingMap (⊤ : MorphismProperty (Set.Iic j)) (ofCocone c)
    ⟨j, le_rfl⟩ ((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).functor.obj
      (Set.iicTopIioEquiv j s))).trans (ofCocone_map_to_top c s.val s.property)
  -- The leg at `s` unfolds to the isomorphism in `h` followed by the leg of the latching object.
  exact (Category.assoc _ _ _).trans ((Iso.inv_comp_eq (ofCoconeObjIso c s.val s.property)).2 h)

/-- Two maps out of the latching object of `ofCocone c` agree if they agree on the legs of
`latchingCocone c`. -/
lemma latchingCocone_hom_ext {F : Set.Iio j ⥤ C} {c : Cocone F} {W : C}
    {f g : MorphismProperty.latchingObj (⊤ : MorphismProperty (Set.Iic j)) (ofCocone c)
      ⟨j, le_rfl⟩ ⟶ W}
    (h : ∀ s, (latchingCocone c).ι.app s ≫ f = (latchingCocone c).ι.app s ≫ g) : f = g := by
  refine colimit.hom_ext fun u ↦ ?_
  obtain ⟨s, rfl⟩ : ∃ s, (latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).functor.obj
      (Set.iicTopIioEquiv j s) = u :=
    ⟨(Set.iicTopIioEquiv j).symm
      ((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).inverse.obj u), by
      rw [OrderIso.apply_symm_apply, latchingIndexIioEquivalence_functor_obj_inverse_obj]⟩
  -- The leg at `s` unfolds to an isomorphism followed by the leg of the latching object.
  exact (cancel_epi (ofCoconeObjIso c s.val s.property).inv).1
    ((Category.assoc _ _ _).symm.trans ((h s).trans (Category.assoc _ _ _)))

variable [HasPushouts C]

/-- The relative-latching corner at the top of `Set.Iic j`. -/
noncomputable def corner (d : Factorisation (subsetMap φ (Set.Iio j))) :
    relativeLatchingObj (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ (topI d) ⟶
      (ofCocone (targetCocone d)).obj ⟨j, le_rfl⟩ :=
  MorphismProperty.relativeLatchingMap ⊤ ⟨j, le_rfl⟩ (topI d)

@[simp, reassoc]
private lemma pushout_inl_corner (d : Factorisation (subsetMap φ (Set.Iio j))) :
    pushout.inl (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))
      (subsetDiagram X (Set.Iic j)) ⟨j, le_rfl⟩) (latchingObjMap ⊤ ⟨j, le_rfl⟩ (topI d)) ≫
        corner d = (topI d).app ⟨j, le_rfl⟩ := by
  exact MorphismProperty.inl_relativeLatchingMap (⊤ : MorphismProperty (Set.Iic j))
    ⟨j, le_rfl⟩ (topI d)

@[simp, reassoc]
private lemma pushout_inr_corner (d : Factorisation (subsetMap φ (Set.Iio j))) :
    pushout.inr (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))
      (subsetDiagram X (Set.Iic j)) ⟨j, le_rfl⟩) (latchingObjMap ⊤ ⟨j, le_rfl⟩ (topI d)) ≫
        corner d = MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))
          (ofCocone (targetCocone d)) ⟨j, le_rfl⟩ := by
  exact MorphismProperty.inr_relativeLatchingMap (⊤ : MorphismProperty (Set.Iic j))
    ⟨j, le_rfl⟩ (topI d)

/-- The cocone appended after factoring the corner. -/
-- The extension statements need the point of this cocone to compute to the factorization object.
@[expose, implicit_reducible]
noncomputable def newCocone (d : Factorisation (subsetMap φ (Set.Iio j)))
    (hf : MapFactorizationData I J' (corner d)) : Cocone d.mid :=
  (latchingCocone (targetCocone d)).extend
    (pushout.inr (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))
      (subsetDiagram X (Set.Iic j)) ⟨j, le_rfl⟩) (latchingObjMap ⊤ ⟨j, le_rfl⟩ (topI d)) ≫ hf.i)

/-- The legs of `newCocone`. -/
lemma newCocone_ι_app (d : Factorisation (subsetMap φ (Set.Iio j)))
    (hf : MapFactorizationData I J' (corner d)) (s : Set.Iio j) :
    (newCocone d hf).ι.app s = (latchingCocone (targetCocone d)).ι.app s ≫
      pushout.inr (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))
        (subsetDiagram X (Set.Iic j)) ⟨j, le_rfl⟩) (latchingObjMap ⊤ ⟨j, le_rfl⟩ (topI d)) ≫ hf.i :=
  (rfl)

/-- Compatibility of the first map with the appended cocone. -/
private lemma compatible_i (d : Factorisation (subsetMap φ (Set.Iio j)))
    (hf : MapFactorizationData I J' (corner d)) :
    ToLast.Compatible d.ι (newCocone d hf)
      (pushout.inl (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))
        (subsetDiagram X (Set.Iic j)) ⟨j, le_rfl⟩)
          (latchingObjMap ⊤ ⟨j, le_rfl⟩ (topI d)) ≫ hf.i) := by
  intro s hs
  let u := (latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).functor.obj
    (Set.iicTopIioEquiv j ⟨s, hs⟩)
  have hu : colimit.ι (latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙
      subsetDiagram X (Set.Iic j)) u ≫ latchingObjMap ⊤ ⟨j, le_rfl⟩ (topI d) =
      d.ι.app ⟨s, hs⟩ ≫ (latchingCocone (targetCocone d)).ι.app ⟨s, hs⟩ := by
    refine (MorphismProperty.ι_latchingObjMap _ _ _ _).trans ?_
    -- The leg of `latchingCocone` at `s` starts with the inverse isomorphism in `topI_app_of_lt`.
    exact (congrArg (fun q ↦ q ≫ _) (topI_app_of_lt d s hs)).trans (Category.assoc _ _ _)
  -- Unfold the map of `subsetDiagram` at the latching index `u`.
  change (subsetDiagram X (Set.Iic j)).map u.obj.hom ≫ _ = _
  rw [← MorphismProperty.ι_latchingMap (W := ⊤) (X := subsetDiagram X (Set.Iic j))
    (j := ⟨j, le_rfl⟩) u, newCocone_ι_app, Category.assoc, pushout.condition_assoc,
    reassoc_of% hu]
  exact Category.assoc _ _ _

/-- Compatibility of the second map with the appended cocone. -/
private lemma compatible_p (d : Factorisation (subsetMap φ (Set.Iio j)))
    (hf : MapFactorizationData I J' (corner d)) :
    FromLast.Compatible d.π (newCocone d hf)
      (hf.p ≫ (ofCoconeObjIsoPt (targetCocone d)).hom) := by
  intro s hs
  have h : (latchingCocone (targetCocone d)).ι.app ⟨s, hs⟩ ≫
      pushout.inr (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))
        (subsetDiagram X (Set.Iic j)) ⟨j, le_rfl⟩) (latchingObjMap ⊤ ⟨j, le_rfl⟩ (topI d)) ≫
      corner d = (targetCocone d).ι.app ⟨s, hs⟩ ≫ (ofCoconeObjIsoPt (targetCocone d)).inv := by
    rw [pushout_inr_corner, latchingCocone_ι_app_comp_latchingMap]
  rw [← hf.fac] at h
  have h' := (Iso.eq_comp_inv _).1 h
  simp only [newCocone_ι_app, Category.assoc] at h' ⊢
  -- The leg of `targetCocone` at `s` unfolds to `d.π.app s` followed by a map of `Y`.
  exact h'

/-- The first natural transformation in an extension. -/
noncomputable def extendI (d : Factorisation (subsetMap φ (Set.Iio j)))
    (hf : MapFactorizationData I J' (corner d)) :=
  toLast d.ι (newCocone d hf)
    (pushout.inl (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))
      (subsetDiagram X (Set.Iic j)) ⟨j, le_rfl⟩) (latchingObjMap ⊤ ⟨j, le_rfl⟩ (topI d)) ≫ hf.i)
    (compatible_i d hf)

/-- The second natural transformation in an extension. -/
noncomputable def extendP (d : Factorisation (subsetMap φ (Set.Iio j)))
    (hf : MapFactorizationData I J' (corner d)) :=
  fromLast d.π (newCocone d hf)
    (hf.p ≫ (ofCoconeObjIsoPt (targetCocone d)).hom) (compatible_p d hf)

/-- The first extended factor below the new stage. -/
@[simp]
lemma extendI_app_of_lt (d : Factorisation (subsetMap φ (Set.Iio j)))
    (hf : MapFactorizationData I J' (corner d)) (s : J) (hs : s < j) :
    (extendI d hf).app ⟨s, hs.le⟩ = d.ι.app ⟨s, hs⟩ ≫
      (ofCoconeObjIso (newCocone d hf) s hs).inv :=
  toLast_app_of_lt _ _ _ _ _ _

/-- The second extended factor below the new stage. -/
@[simp]
lemma extendP_app_of_lt (d : Factorisation (subsetMap φ (Set.Iio j)))
    (hf : MapFactorizationData I J' (corner d)) (s : J) (hs : s < j) :
    (extendP d hf).app ⟨s, hs.le⟩ = (ofCoconeObjIso (newCocone d hf) s hs).hom ≫
      d.π.app ⟨s, hs⟩ :=
  fromLast_app_of_lt _ _ _ _ _ _

/-- The first extended factor at the new stage. -/
@[simp]
lemma extendI_app_top (d : Factorisation (subsetMap φ (Set.Iio j)))
    (hf : MapFactorizationData I J' (corner d)) :
    (extendI d hf).app ⟨j, by simp⟩ =
      (pushout.inl (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))
        (subsetDiagram X (Set.Iic j)) ⟨j, le_rfl⟩) (latchingObjMap ⊤ ⟨j, le_rfl⟩ (topI d)) ≫ hf.i) ≫
        (ofCoconeObjIsoPt (newCocone d hf)).inv :=
  toLast_app_top _ _ _ _

/-- The second extended factor at the new stage. -/
@[simp]
lemma extendP_app_top (d : Factorisation (subsetMap φ (Set.Iio j)))
    (hf : MapFactorizationData I J' (corner d)) :
    (extendP d hf).app ⟨j, by simp⟩ = (ofCoconeObjIsoPt (newCocone d hf)).hom ≫
      (hf.p ≫ (ofCoconeObjIsoPt (targetCocone d)).hom) :=
  fromLast_app_top _ _ _ _

/-- Add the stage `j` using a chosen factorization of its corner. -/
noncomputable abbrev extend (d : Factorisation (subsetMap φ (Set.Iio j)))
    (hf : MapFactorizationData I J' (corner d)) : Factorisation (subsetMap φ (Set.Iic j)) where
  mid := ofCocone (newCocone d hf)
  ι := extendI d hf
  π := extendP d hf
  ι_π := by
    ext ⟨s, hs⟩
    by_cases h : s < j
    · rw [NatTrans.comp_app, extendI_app_of_lt d hf s h, extendP_app_of_lt d hf s h]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      exact d.ι_π_app ⟨s, h⟩
    · obtain rfl : s = j := le_antisymm hs (by simpa using h)
      have h : pushout.inl (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic s))
          (subsetDiagram X (Set.Iic s)) ⟨s, le_rfl⟩) (latchingObjMap ⊤ ⟨s, le_rfl⟩ (topI d)) ≫
          corner d = φ.app s ≫ (ofCoconeObjIsoPt (targetCocone d)).inv := by
        rw [pushout_inl_corner, topI_app_top]
      rw [← hf.fac] at h
      have h' := (Iso.eq_comp_inv _).1 h
      have h'' : ((pushout.inl (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic s))
          (subsetDiagram X (Set.Iic s)) ⟨s, le_rfl⟩) (latchingObjMap ⊤ ⟨s, le_rfl⟩ (topI d)) ≫
          hf.i) ≫ (ofCoconeObjIsoPt (newCocone d hf)).inv) ≫
          (ofCoconeObjIsoPt (newCocone d hf)).hom ≫ hf.p ≫
            (ofCoconeObjIsoPt (targetCocone d)).hom = φ.app s := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc] at h' ⊢
        exact h'
      rw [NatTrans.comp_app, extendI_app_top d hf, extendP_app_top d hf]
      -- The point of `targetCocone d` in `h''` computes to `Y.obj s`.
      exact h''

end LatchingColimits

end FactorizationOn

end CategoryTheory.MorphismProperty.WellOrder
