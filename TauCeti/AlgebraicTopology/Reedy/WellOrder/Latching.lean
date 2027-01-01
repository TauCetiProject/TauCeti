/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Reedy.Pair
public import TauCeti.Order.Interval.Set.OrderIso

/-!
# Latching objects of diagrams on a preorder

Let `J` be a preorder with all morphisms in the degree-increasing class. The index category of
the latching object at `j` is equivalent to the interval `Set.Iio j`
(`CategoryTheory.MorphismProperty.latchingIndexIioEquivalence`).

The latching object at `j` of a diagram `X` on `J` depends only on the restriction of `X` to
`Set.Iic j`: it is the latching object of this restriction at the top element
(`CategoryTheory.MorphismProperty.WellOrder.iicTopLatchingObjIso`), compatibly with the latching
maps.

The declarations in `CategoryTheory.MorphismProperty.WellOrder` are auxiliary API for
the Reedy factorization and lifting constructions on a well-order; no model structure is assumed.
-/

public section

open CategoryTheory Limits MorphismProperty

universe w v u

namespace CategoryTheory.MorphismProperty.WellOrder

section Restriction

variable {J : Type w} [Preorder J] {C : Type u} [Category.{v} C]

/-- Restrict a diagram to a subset of its index type. -/
abbrev subsetDiagram (X : J ⥤ C) (s : Set J) : s ⥤ C :=
  s.subtypeVal_monotone.functor ⋙ X

/-- Restrict a natural transformation to a subset of its index type. -/
abbrev subsetMap {X Y : J ⥤ C} (φ : X ⟶ Y) (s : Set J) :
    subsetDiagram X s ⟶ subsetDiagram Y s :=
  Functor.whiskerLeft _ φ

/-- Let `F : K ⥤ J` be a functor of preorders. The map of `F ⋙ X` at `f : k₁ ⟶ k₂` is a transition
map of the restriction of `X` to the closed interval below `F.obj k₂`. -/
lemma comp_map_eq_subsetDiagram_map {K : Type*} [Preorder K] (X : J ⥤ C) (F : K ⥤ J) {k₁ k₂ : K}
    (f : k₁ ⟶ k₂) :
    (F ⋙ X).map f = (subsetDiagram X (Set.Iic (F.obj k₂))).map
      (homOfLE (leOfHom (F.map f)) :
        (⟨F.obj k₁, leOfHom (F.map f)⟩ : Set.Iic (F.obj k₂)) ⟶ ⟨F.obj k₂, le_rfl⟩) :=
  -- Both sides unfold to the image under `X` of a morphism of the preorder `J`.
  congrArg (fun q ↦ X.map q) (Subsingleton.elim _ _)

end Restriction

end CategoryTheory.MorphismProperty.WellOrder

namespace CategoryTheory.MorphismProperty

variable {J : Type w} [Preorder J]

/-- For a preorder `J`, the equivalence between the interval `Set.Iio j` and the index category
of the latching object at `j`. It sends `i < j` to the morphism `i ⟶ j`. -/
-- Statements on latching diagrams need the object values of this equivalence.
@[expose]
def latchingIndexIioEquivalence (j : J) :
    Set.Iio j ≌ (latchingIndex (⊤ : MorphismProperty J) j).FullSubcategory where
  functor :=
    { obj s := ⟨Over.mk (homOfLE s.property.le),
        (latchingIndex_iff (⊤ : MorphismProperty J) j _).2 ⟨by simp, by
          intro h
          let _ : IsIso (homOfLE s.property.le) := h
          exact s.property.not_ge (leOfHom (inv (homOfLE s.property.le)))⟩⟩
      map f := ObjectProperty.homMk (Over.homMk (homOfLE (leOfHom f)))
      map_id _ := by ext; simp
      map_comp _ _ := by ext; simp }
  inverse :=
    { obj u := ⟨u.obj.left, lt_of_le_not_ge (leOfHom u.obj.hom) fun h ↦
        ((latchingIndex_iff (⊤ : MorphismProperty J) j _).1 u.property).2
          ⟨homOfLE h, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
      map f := homOfLE (leOfHom f.hom.left)
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intros
    apply Subsingleton.elim)
  counitIso := NatIso.ofComponents (fun f ↦ ObjectProperty.isoMk _
    (Over.isoMk (Iso.refl _) (by apply Subsingleton.elim))) (by
      intros
      ext
      exact Subsingleton.elim _ _)
  functor_unitIso_comp s := by
    ext
    exact Subsingleton.elim _ _

/-- The latching index of `s : Set.Iio j` is a morphism out of `s`. -/
@[simp]
lemma latchingIndexIioEquivalence_functor_obj_obj_left (j : J) (s : Set.Iio j) :
    ((latchingIndexIioEquivalence j).functor.obj s).obj.left = s.val := rfl

/-- The latching index of `s : Set.Iio j` is the morphism `s ⟶ j`. -/
@[simp]
lemma latchingIndexIioEquivalence_functor_obj_obj_hom (j : J) (s : Set.Iio j) :
    ((latchingIndexIioEquivalence j).functor.obj s).obj.hom = homOfLE s.property.le := rfl

/-- The element of `Set.Iio j` of a latching index is its source. -/
@[simp]
lemma coe_latchingIndexIioEquivalence_inverse_obj (j : J)
    (u : (latchingIndex (⊤ : MorphismProperty J) j).FullSubcategory) :
    ((latchingIndexIioEquivalence j).inverse.obj u).val = u.obj.left := rfl

/-- The element of `Set.Iio j` of the latching index of `s` is `s`. -/
@[simp]
lemma latchingIndexIioEquivalence_inverse_obj_functor_obj (j : J) (s : Set.Iio j) :
    (latchingIndexIioEquivalence j).inverse.obj
      ((latchingIndexIioEquivalence j).functor.obj s) = s :=
  Subtype.ext (by simp)

/-- Every latching index is the latching index of its element of `Set.Iio j`. -/
@[simp]
lemma latchingIndexIioEquivalence_functor_obj_inverse_obj (j : J)
    (u : (latchingIndex (⊤ : MorphismProperty J) j).FullSubcategory) :
    (latchingIndexIioEquivalence j).functor.obj
      ((latchingIndexIioEquivalence j).inverse.obj u) = u := by
  ext
  -- Compute the two object functions.
  rfl

end CategoryTheory.MorphismProperty

namespace CategoryTheory.MorphismProperty.WellOrder

variable {J : Type w} [Preorder J]

/-- The index categories of the latching object at the top of `Set.Iic j` and of the latching object
at `j` are equivalent. -/
-- Statements on latching diagrams need the object values of this equivalence.
@[expose]
def iicTopLatchingEquivalence (j : J) :
    (latchingIndex (⊤ : MorphismProperty (Set.Iic j))
      (⟨j, le_rfl⟩ : Set.Iic j)).FullSubcategory ≌
    (latchingIndex (⊤ : MorphismProperty J) j).FullSubcategory :=
  ((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).symm.trans
    (Set.iicTopIioEquiv j).symm.equivalence).trans (latchingIndexIioEquivalence j)

/-- The equivalence of latching index categories preserves the source of a latching index. -/
@[simp]
lemma iicTopLatchingEquivalence_functor_obj_obj_left (j : J)
    (u : (latchingIndex (⊤ : MorphismProperty (Set.Iic j))
      (⟨j, le_rfl⟩ : Set.Iic j)).FullSubcategory) :
    ((iicTopLatchingEquivalence j).functor.obj u).obj.left = u.obj.left.val := rfl

/-- The inverse equivalence of latching index categories preserves the source of a latching
index. -/
@[simp]
lemma coe_iicTopLatchingEquivalence_inverse_obj_obj_left (j : J)
    (u : (latchingIndex (⊤ : MorphismProperty J) j).FullSubcategory) :
    ((iicTopLatchingEquivalence j).inverse.obj u).obj.left.val = u.obj.left := rfl

variable {C : Type u} [Category.{v} C]

/-- If `C` has the colimits that define latching objects at `j`, it has those that define latching
objects at the top of `Set.Iic j`. -/
instance hasColimitsOfShape_latchingIndex_iicTop (j : J)
    [HasColimitsOfShape (latchingIndex (⊤ : MorphismProperty J) j).FullSubcategory C] :
    HasColimitsOfShape (latchingIndex (⊤ : MorphismProperty (Set.Iic j))
      (⟨j, le_rfl⟩ : Set.Iic j)).FullSubcategory C :=
  hasColimitsOfShape_of_equivalence (iicTopLatchingEquivalence j).symm

/-- For a diagram `X` on `J`, the latching diagram at the top of `Set.Iic j` of the restriction of
`X` is the latching diagram of `X` at `j`. -/
private def iicTopLatchingDiagramIso (X : J ⥤ C) (j : J) :
    (iicTopLatchingEquivalence j).functor ⋙ latchingDiagram (⊤ : MorphismProperty J) j ⋙ X ≅
      latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙
        subsetDiagram X (Set.Iic j) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
    -- The maps of both diagrams unfold to images under `X` of morphisms of the preorder `J`.
    change X.map _ ≫ 𝟙 _ = 𝟙 _ ≫ X.map _
    rw [Category.comp_id, Category.id_comp]
    exact congrArg (fun q ↦ X.map q) (Subsingleton.elim _ _)

section

variable (X : J ⥤ C) (j : J) [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ X)]
  [HasColimit (latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙
    subsetDiagram X (Set.Iic j))]

/-- For a diagram `X` on `J`, the latching object at the top of `Set.Iic j` of the restriction of
`X` is the latching object of `X` at `j`. -/
noncomputable def iicTopLatchingObjIso :
    MorphismProperty.latchingObj (⊤ : MorphismProperty (Set.Iic j)) (subsetDiagram X (Set.Iic j))
      ⟨j, le_rfl⟩ ≅ MorphismProperty.latchingObj (⊤ : MorphismProperty J) X j :=
  HasColimit.isoOfEquivalence (iicTopLatchingEquivalence j) (iicTopLatchingDiagramIso X j)

/-- The component of the comparison of latching objects at a latching index. -/
@[reassoc (attr := simp)]
lemma ι_iicTopLatchingObjIso_hom
    (u : (latchingIndex (⊤ : MorphismProperty (Set.Iic j))
      (⟨j, le_rfl⟩ : Set.Iic j)).FullSubcategory) :
    colimit.ι (latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙
      subsetDiagram X (Set.Iic j)) u ≫ (iicTopLatchingObjIso X j).hom =
    colimit.ι (latchingDiagram (⊤ : MorphismProperty J) j ⋙ X)
      ((iicTopLatchingEquivalence j).functor.obj u) := by
  rw [iicTopLatchingObjIso, HasColimit.ι_isoOfEquivalence_hom]
  -- The components of `iicTopLatchingDiagramIso` are identities.
  exact Category.id_comp _

/-- The comparison of latching objects commutes with the latching maps. -/
@[reassoc (attr := simp)]
lemma iicTopLatchingObjIso_hom_latchingMap :
    (iicTopLatchingObjIso X j).hom ≫ MorphismProperty.latchingMap (⊤ : MorphismProperty J) X j =
      MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))
        (subsetDiagram X (Set.Iic j)) ⟨j, le_rfl⟩ := by
  refine colimit.hom_ext fun u ↦ ?_
  rw [ι_iicTopLatchingObjIso_hom_assoc, MorphismProperty.ι_latchingMap]
  refine (MorphismProperty.ι_latchingMap (⊤ : MorphismProperty J) X j _).trans ?_
  -- The map of `subsetDiagram` unfolds to the image under `X` of a morphism of `J`.
  exact congrArg (fun q ↦ X.map q) (Subsingleton.elim _ _)

end

end CategoryTheory.MorphismProperty.WellOrder
