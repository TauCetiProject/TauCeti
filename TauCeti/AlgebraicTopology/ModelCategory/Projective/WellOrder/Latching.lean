/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Reedy.Pair
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.PrincipalSeg
public import Mathlib.Order.Interval.Set.InitialSeg

/-!
# Latching maps for diagrams on a well-order

The latching object at `t` is the colimit over the strict initial segment below `t`.
The strict-interval presentation is compared with upstream Reedy latching through one
equivalence of indexing categories. All functoriality and stability under retracts come from
`TauCeti.AlgebraicTopology.Reedy.Pair`.
-/

-- Later map statements compute objects of these diagram functors and cocones.
@[expose] public section

open CategoryTheory Limits MorphismProperty

universe w v u

namespace HomotopicalAlgebra.Projective.WellOrder

variable {J : Type w} [LinearOrder J] {C : Type u} [Category.{v} C]

/-- The strict initial segment of a diagram below `t`. -/
abbrev restriction (X : J ⥤ C) (t : J) : Set.Iio t ⥤ C :=
  (Set.principalSegIio t).monotone.functor ⋙ X

/-- The natural transformation induced on strict initial segments. -/
abbrev restrictionMap {S T : J ⥤ C} (φ : S ⟶ T) (t : J) :
    restriction S t ⟶ restriction T t :=
  Functor.whiskerLeft _ φ

/-- The latching object of a diagram at `t`. -/
noncomputable abbrev latchingObj (X : J ⥤ C) (t : J) [HasColimit (restriction X t)] : C :=
  colimit (restriction X t)

/-- The canonical map from the latching object to the value at `t`. -/
noncomputable def latchingMap (X : J ⥤ C) (t : J) [HasColimit (restriction X t)] :
    latchingObj X t ⟶ X.obj t :=
  colimit.desc _ ((Set.principalSegIio t).cocone X)

@[simp, reassoc]
lemma colimit_ι_latchingMap (X : J ⥤ C) (t : J) [HasColimit (restriction X t)]
    (s : Set.Iio t) :
    colimit.ι (restriction X t) s ≫ latchingMap X t = X.map (homOfLE s.property.le) := by
  simp [latchingMap]

/-- Naturality of the ordinary latching maps. -/
lemma latchingMap_naturality {S T : J ⥤ C} (φ : S ⟶ T) (t : J)
    [HasColimit (restriction S t)] [HasColimit (restriction T t)] :
    latchingMap S t ≫ φ.app t = colimMap (restrictionMap φ t) ≫ latchingMap T t := by
  apply colimit.hom_ext
  intro s
  simp only [colimit_ι_latchingMap_assoc, ι_colimMap_assoc, restrictionMap,
    colimit_ι_latchingMap, Functor.whiskerLeft_app]
  exact φ.naturality (homOfLE s.property.le)

/-- The relative latching map of a natural transformation at `t`. -/
noncomputable def relativeLatchingMap {S T : J ⥤ C} (φ : S ⟶ T) (t : J)
    [HasColimit (restriction S t)] [HasColimit (restriction T t)]
    [HasPushout (latchingMap S t) (colimMap (restrictionMap φ t))] :
    pushout (latchingMap S t) (colimMap (restrictionMap φ t)) ⟶ T.obj t :=
  pushout.desc (φ.app t) (latchingMap T t) (latchingMap_naturality φ t)

@[simp, reassoc]
lemma pushout_inl_relativeLatchingMap {S T : J ⥤ C} (φ : S ⟶ T) (t : J)
    [HasColimit (restriction S t)] [HasColimit (restriction T t)]
    [HasPushout (latchingMap S t) (colimMap (restrictionMap φ t))] :
    pushout.inl (latchingMap S t) (colimMap (restrictionMap φ t)) ≫
      relativeLatchingMap φ t = φ.app t := by
  simp [relativeLatchingMap]

@[simp, reassoc]
lemma pushout_inr_relativeLatchingMap {S T : J ⥤ C} (φ : S ⟶ T) (t : J)
    [HasColimit (restriction S t)] [HasColimit (restriction T t)]
    [HasPushout (latchingMap S t) (colimMap (restrictionMap φ t))] :
    pushout.inr (latchingMap S t) (colimMap (restrictionMap φ t)) ≫
      relativeLatchingMap φ t = latchingMap T t := by
  simp [relativeLatchingMap]

/-- The strict initial segment as the upstream latching indexing category. -/
def latchingIndexIioFunctor (j : J) :
    Set.Iio j ⥤ (latchingIndex (⊤ : MorphismProperty J) j).FullSubcategory where
  obj s := ⟨Over.mk (homOfLE s.property.le),
    (latchingIndex_iff (⊤ : MorphismProperty J) j _).2 ⟨by simp, by
    intro h
    let _ : IsIso (homOfLE s.property.le) := h
    exact s.property.ne (le_antisymm s.property.le
      (leOfHom (inv (homOfLE s.property.le))))⟩⟩
  map f := ObjectProperty.homMk (Over.homMk (homOfLE (leOfHom f)))
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

/-- Recover a strict lower element from an upstream latching index. -/
def latchingIndexIioInverse (j : J) :
    (latchingIndex (⊤ : MorphismProperty J) j).FullSubcategory ⥤ Set.Iio j where
  obj f := ⟨f.obj.left, lt_of_le_of_ne (leOfHom f.obj.hom) (by
    intro h
    apply ((latchingIndex_iff (⊤ : MorphismProperty J) j _).1 f.property).2
    exact homOfLE_isIso_of_eq (leOfHom f.obj.hom) h)⟩
  map f := homOfLE (leOfHom f.hom.left)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The single equivalence identifying strict intervals and upstream latching indices. -/
def latchingIndexIioEquivalence (j : J) :
    Set.Iio j ≌ (latchingIndex (⊤ : MorphismProperty J) j).FullSubcategory where
  functor := latchingIndexIioFunctor j
  inverse := latchingIndexIioInverse j
  unitIso := NatIso.ofComponents (fun s ↦ eqToIso (by
    ext
    simp [latchingIndexIioFunctor, latchingIndexIioInverse])) (by
    intros
    apply Subsingleton.elim)
  counitIso := NatIso.ofComponents (fun f ↦ ObjectProperty.isoMk _
    (Over.isoMk (Iso.refl _) (by apply Subsingleton.elim))) (by
      intros
      ext
      exact Subsingleton.elim _ _)
  functor_unitIso_comp s := by
    ext
    simp [latchingIndexIioFunctor, latchingIndexIioInverse]

/-- The two strict-prefix diagrams agree componentwise. -/
def latchingDiagramIioIso (X : J ⥤ C) (j : J) :
    (latchingIndexIioEquivalence j).functor ⋙ latchingDiagram (⊤ : MorphismProperty J) j ⋙ X ≅
      restriction X j :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro a b f
    simp only [latchingIndexIioEquivalence, latchingIndexIioFunctor, Functor.comp_obj,
      Functor.comp_map, Iso.refl_hom, Category.comp_id, Category.id_comp]
    apply congrArg (fun q ↦ X.map q)
    exact Subsingleton.elim _ _)

@[simp]
lemma latchingDiagramIioIso_hom_app (X : J ⥤ C) (j : J) (s : Set.Iio j) :
    (latchingDiagramIioIso X j).hom.app s = 𝟙 _ := rfl

@[simp]
lemma latchingDiagramIioIso_inv_app (X : J ⥤ C) (j : J) (s : Set.Iio j) :
    (latchingDiagramIioIso X j).inv.app s = 𝟙 _ := rfl

/-- The strict-interval and upstream latching objects are isomorphic. -/
noncomputable def latchingObjIioIso (X : J ⥤ C) (j : J)
    [HasColimit (restriction X j)]
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ X)] :
    latchingObj X j ≅ MorphismProperty.latchingObj (⊤ : MorphismProperty J) X j :=
  HasColimit.isoOfEquivalence (latchingIndexIioEquivalence j) (latchingDiagramIioIso X j)

@[reassoc (attr := simp)]
lemma ι_latchingObjIioIso_hom (X : J ⥤ C) (j : J)
    [HasColimit (restriction X j)]
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ X)] (s : Set.Iio j) :
    colimit.ι (restriction X j) s ≫ (latchingObjIioIso X j).hom =
      colimit.ι (latchingDiagram (⊤ : MorphismProperty J) j ⋙ X)
        ((latchingIndexIioEquivalence j).functor.obj s) := by
  rw [latchingObjIioIso, HasColimit.ι_isoOfEquivalence_hom]
  rw [latchingDiagramIioIso_inv_app]
  exact Category.id_comp _

@[simp, reassoc]
lemma latchingObjIioIso_hom_latchingMap (X : J ⥤ C) (j : J)
    [HasColimit (restriction X j)]
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ X)] :
    (latchingObjIioIso X j).hom ≫ MorphismProperty.latchingMap (⊤ : MorphismProperty J) X j =
      latchingMap X j := by
  apply colimit.hom_ext
  intro s
  rw [← Category.assoc, ι_latchingObjIioIso_hom]
  simp [latchingIndexIioEquivalence, latchingIndexIioFunctor]

@[simp, reassoc]
lemma latchingObjIioIso_hom_latchingObjMap {S T : J ⥤ C} (φ : S ⟶ T) (j : J)
    [HasColimit (restriction S j)] [HasColimit (restriction T j)]
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ S)]
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ T)] :
    (latchingObjIioIso S j).hom ≫ MorphismProperty.latchingObjMap ⊤ j φ =
      colimMap (restrictionMap φ j) ≫ (latchingObjIioIso T j).hom := by
  apply colimit.hom_ext
  intro s
  simp [latchingIndexIioEquivalence, latchingIndexIioFunctor]

section

variable [HasColimitsOfSize.{w, w} C] [HasPushouts C]

/-- The old chosen pushout also presents the upstream relative-latching span. -/
lemma relativeLatchingIioIsPushout {S T : J ⥤ C} (φ : S ⟶ T) (j : J) :
    IsPushout (MorphismProperty.latchingMap (⊤ : MorphismProperty J) S j)
      (MorphismProperty.latchingObjMap ⊤ j φ)
      (pushout.inl (latchingMap S j) (colimMap (restrictionMap φ j)))
      ((latchingObjIioIso T j).inv ≫
        pushout.inr (latchingMap S j) (colimMap (restrictionMap φ j))) :=
  (IsPushout.of_hasPushout (latchingMap S j) (colimMap (restrictionMap φ j))).of_iso'
    (latchingObjIioIso S j).symm (Iso.refl _) (latchingObjIioIso T j).symm
    (Iso.refl _)
    (by
      rw [← cancel_epi (latchingObjIioIso S j).hom]
      simp)
    (by
      rw [← cancel_epi (latchingObjIioIso S j).hom]
      simp only [Iso.symm_hom, Iso.hom_inv_id_assoc]
      rw [← Category.assoc, latchingObjIioIso_hom_latchingObjMap]
      simp)
    (by simp) (by simp)

/-- Comparison of old and upstream relative-latching objects. -/
noncomputable def relativeLatchingObjIioIso {S T : J ⥤ C} (φ : S ⟶ T) (j : J) :
    pushout (latchingMap S j) (colimMap (restrictionMap φ j)) ≅
      relativeLatchingObj (⊤ : MorphismProperty J) j φ :=
  (relativeLatchingIioIsPushout φ j).isoIsPushout _ _ (IsPushout.of_hasPushout _ _)

@[reassoc (attr := simp)]
lemma inl_relativeLatchingObjIioIso {S T : J ⥤ C} (φ : S ⟶ T) (j : J) :
    pushout.inl (latchingMap S j) (colimMap (restrictionMap φ j)) ≫
      (relativeLatchingObjIioIso φ j).hom =
        pushout.inl (MorphismProperty.latchingMap (⊤ : MorphismProperty J) S j)
          (MorphismProperty.latchingObjMap ⊤ j φ) :=
  (relativeLatchingIioIsPushout φ j).inl_isoIsPushout_hom _ _ _

@[reassoc]
lemma inr_relativeLatchingObjIioIso {S T : J ⥤ C} (φ : S ⟶ T) (j : J) :
    ((latchingObjIioIso T j).inv ≫
      pushout.inr (latchingMap S j) (colimMap (restrictionMap φ j))) ≫
        (relativeLatchingObjIioIso φ j).hom =
      pushout.inr (MorphismProperty.latchingMap (⊤ : MorphismProperty J) S j)
        (MorphismProperty.latchingObjMap ⊤ j φ) :=
  (relativeLatchingIioIsPushout φ j).inr_isoIsPushout_hom _ _ _

/-- The strict-interval and upstream relative-latching maps are isomorphic arrows. -/
noncomputable def arrowIsoIioRelativeLatchingMap {S T : J ⥤ C} (φ : S ⟶ T) (j : J) :
    Arrow.mk (relativeLatchingMap φ j) ≅
      Arrow.mk (MorphismProperty.relativeLatchingMap (⊤ : MorphismProperty J) j φ) :=
  Arrow.isoMk (relativeLatchingObjIioIso φ j) (Iso.refl _) (by
    simp only [Arrow.mk_hom, Iso.refl_hom, Category.comp_id]
    apply (relativeLatchingIioIsPushout φ j).hom_ext
    · simp
    · rw [← Category.assoc, inr_relativeLatchingObjIioIso]
      simp only [MorphismProperty.inr_relativeLatchingMap]
      rw [← cancel_epi (latchingObjIioIso T j).hom]
      simp)

end

/-- Upstream Reedy membership is detected by the strict-interval latching corners. -/
lemma reedyLeft_iff_iio_relativeLatchingMap (I : MorphismProperty C)
    [HasColimitsOfSize.{w, w} C] [HasPushouts C] [I.RespectsIso]
    {S T : J ⥤ C} (φ : S ⟶ T) :
    reedyLeft (⊤ : MorphismProperty J) I φ ↔ ∀ j, I (relativeLatchingMap φ j) := by
  rw [reedyLeft_iff]
  exact forall_congr' fun j ↦ (I.arrow_mk_iso_iff (arrowIsoIioRelativeLatchingMap φ j)).symm

end HomotopicalAlgebra.Projective.WellOrder
