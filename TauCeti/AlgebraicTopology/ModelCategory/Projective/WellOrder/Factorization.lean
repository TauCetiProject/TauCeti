/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Projective.WellOrder.Interval

/-!
# Factorizations on initial intervals of a well-order

A factorization on a subset consists of an intermediate diagram and two natural
transformations with the prescribed composite. One extension step forms the pushout
of the previous intermediate latching object and the new source object, factors its
corner, and appends the result. The explicit corner factorization is retained.
-/

-- Later map statements compute objects of these diagram functors and cocones.
@[expose] public section

open CategoryTheory Limits MorphismProperty

universe w v u

namespace HomotopicalAlgebra.Projective.WellOrder

open SmallObject SuccStruct

variable {J : Type w} [LinearOrder J] {C : Type u} [Category.{v} C]

/-- Restrict a diagram to a subset of its index type. -/
abbrev subsetDiagram (X : J ⥤ C) (s : Set J) : s ⥤ C :=
  s.subtypeVal_monotone.functor ⋙ X

lemma subsetDiagram_map (X : J ⥤ C) (s : Set J) {a b : s} (f : a ⟶ b) :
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

lemma fac_app (d : FactorizationOn φ s) (a : s) :
    d.i.app a ≫ d.p.app a = φ.app a.val := by
  exact congr_app d.fac a

/-- The cocone over the previous intermediate diagram with point `Y.obj j`. -/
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

/-- The corner which is factored in order to add the stage `j`. -/
noncomputable def corner (d : FactorizationOn φ (Set.Iio j))
    [HasColimit (restriction X j)] [HasColimit d.Z]
    [HasPushout (latchingMap X j) (colimMap d.i)] :
    pushout (latchingMap X j) (colimMap d.i) ⟶ Y.obj j :=
  pushout.desc (φ.app j) (colimit.desc d.Z (targetCocone d)) (by
    apply colimit.hom_ext
    intro s
    simp only [colimit_ι_latchingMap_assoc, ι_colimMap_assoc, colimit.ι_desc,
      targetCocone]
    rw [← Category.assoc, fac_app]
    exact φ.naturality (homOfLE s.property.le))

@[simp, reassoc]
lemma pushout_inl_corner (d : FactorizationOn φ (Set.Iio j))
    [HasColimit (restriction X j)] [HasColimit d.Z]
    [HasPushout (latchingMap X j) (colimMap d.i)] :
    pushout.inl (latchingMap X j) (colimMap d.i) ≫ corner d = φ.app j := by
  unfold corner
  apply pushout.inl_desc

@[simp, reassoc]
lemma pushout_inr_corner (d : FactorizationOn φ (Set.Iio j))
    [HasColimit (restriction X j)] [HasColimit d.Z]
    [HasPushout (latchingMap X j) (colimMap d.i)] :
    pushout.inr (latchingMap X j) (colimMap d.i) ≫ corner d =
      colimit.desc d.Z (targetCocone d) := by
  unfold corner
  apply pushout.inr_desc

variable {I J' : MorphismProperty C}

/-- The cocone appended after factoring the new corner. -/
@[implicit_reducible]
noncomputable def newCocone (d : FactorizationOn φ (Set.Iio j))
    [HasColimit (restriction X j)] [HasColimit d.Z]
    [HasPushout (latchingMap X j) (colimMap d.i)]
    (hf : MapFactorizationData I J' (corner d)) : Cocone d.Z where
  pt := hf.Z
  ι :=
    { app s := colimit.ι d.Z s ≫ pushout.inr (latchingMap X j) (colimMap d.i) ≫ hf.i
      naturality s s' f := by
        dsimp
        simp only [← Category.assoc, colimit.w, Category.comp_id] }

/-- Compatibility of the first map at the new stage. -/
lemma compatible_i (d : FactorizationOn φ (Set.Iio j))
    [HasColimit (restriction X j)] [HasColimit d.Z]
    [HasPushout (latchingMap X j) (colimMap d.i)]
    (hf : MapFactorizationData I J' (corner d)) :
    ToLast.Compatible d.i (newCocone d hf)
      (pushout.inl (latchingMap X j) (colimMap d.i) ≫ hf.i) := by
  intro s hs
  dsimp [newCocone]
  rw [← colimit_ι_latchingMap X j ⟨s, hs⟩]
  slice_lhs 2 3 => rw [pushout.condition]
  slice_lhs 1 2 => rw [ι_colimMap]
  simp only [Category.assoc]

/-- Compatibility of the second map at the new stage. -/
lemma compatible_p (d : FactorizationOn φ (Set.Iio j))
    [HasColimit (restriction X j)] [HasColimit d.Z]
    [HasPushout (latchingMap X j) (colimMap d.i)]
    (hf : MapFactorizationData I J' (corner d)) :
    FromLast.Compatible d.p (newCocone d hf) hf.p := by
  intro s hs
  dsimp [newCocone]
  simp only [Category.assoc, hf.fac, pushout_inr_corner]
  exact colimit.ι_desc (targetCocone d) ⟨s, hs⟩

/-- The first natural transformation in an extension. -/
noncomputable abbrev extendI (d : FactorizationOn φ (Set.Iio j))
    [HasColimit (restriction X j)] [HasColimit d.Z]
    [HasPushout (latchingMap X j) (colimMap d.i)]
    (hf : MapFactorizationData I J' (corner d)) :=
  toLast d.i (newCocone d hf) (pushout.inl (latchingMap X j) (colimMap d.i) ≫ hf.i)
    (compatible_i d hf)

/-- The second natural transformation in an extension. -/
noncomputable abbrev extendP (d : FactorizationOn φ (Set.Iio j))
    [HasColimit (restriction X j)] [HasColimit d.Z]
    [HasPushout (latchingMap X j) (colimMap d.i)]
    (hf : MapFactorizationData I J' (corner d)) :=
  fromLast d.p (newCocone d hf) hf.p (compatible_p d hf)

lemma extendI_app_of_lt (d : FactorizationOn φ (Set.Iio j))
    [HasColimit (restriction X j)] [HasColimit d.Z]
    [HasPushout (latchingMap X j) (colimMap d.i)]
    (hf : MapFactorizationData I J' (corner d)) (s : J) (hs : s < j) :
    (extendI d hf).app ⟨s, hs.le⟩ = d.i.app ⟨s, hs⟩ ≫
      (ofCoconeObjIso (newCocone d hf) s hs).inv :=
  toLast_app_of_lt _ _ _ _ _ _

lemma extendP_app_of_lt (d : FactorizationOn φ (Set.Iio j))
    [HasColimit (restriction X j)] [HasColimit d.Z]
    [HasPushout (latchingMap X j) (colimMap d.i)]
    (hf : MapFactorizationData I J' (corner d)) (s : J) (hs : s < j) :
    (extendP d hf).app ⟨s, hs.le⟩ = (ofCoconeObjIso (newCocone d hf) s hs).hom ≫
      d.p.app ⟨s, hs⟩ :=
  fromLast_app_of_lt _ _ _ _ _ _

lemma extendI_app_top (d : FactorizationOn φ (Set.Iio j))
    [HasColimit (restriction X j)] [HasColimit d.Z]
    [HasPushout (latchingMap X j) (colimMap d.i)]
    (hf : MapFactorizationData I J' (corner d)) :
    (extendI d hf).app ⟨j, by simp⟩ =
      (pushout.inl (latchingMap X j) (colimMap d.i) ≫ hf.i) ≫
        (ofCoconeObjIsoPt (newCocone d hf)).inv :=
  toLast_app_top _ _ _ _

lemma extendP_app_top (d : FactorizationOn φ (Set.Iio j))
    [HasColimit (restriction X j)] [HasColimit d.Z]
    [HasPushout (latchingMap X j) (colimMap d.i)]
    (hf : MapFactorizationData I J' (corner d)) :
    (extendP d hf).app ⟨j, by simp⟩ = (ofCoconeObjIsoPt (newCocone d hf)).hom ≫ hf.p :=
  fromLast_app_top _ _ _ _

/-- Add the stage `j` using a chosen factorization of its corner. -/
noncomputable abbrev extend (d : FactorizationOn φ (Set.Iio j))
    [HasColimit (restriction X j)] [HasColimit d.Z]
    [HasPushout (latchingMap X j) (colimMap d.i)]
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
        _ = (pushout.inl (latchingMap X s) (colimMap d.i) ≫ hf.i) ≫
            ((ofCoconeObjIsoPt (newCocone d hf)).inv ≫
              (ofCoconeObjIsoPt (newCocone d hf)).hom ≫ hf.p) := by
          rw [Category.assoc, Category.assoc]
        _ = (pushout.inl (latchingMap X s) (colimMap d.i) ≫ hf.i) ≫ hf.p := by
          rw [Iso.inv_hom_id_assoc]
        _ = pushout.inl (latchingMap X s) (colimMap d.i) ≫ (hf.i ≫ hf.p) :=
          Category.assoc _ _ _
        _ = pushout.inl (latchingMap X s) (colimMap d.i) ≫ corner d := by
          rw [hf.fac]
        _ = φ.app s := pushout_inl_corner d
        _ = (subsetMap φ (Set.Iic s)).app ⟨s, hs⟩ := rfl

end FactorizationOn

end HomotopicalAlgebra.Projective.WellOrder
