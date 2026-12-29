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
The strict-interval presentation is compared with Reedy latching through one
equivalence of indexing categories. All functoriality and stability under retracts come from
`TauCeti.AlgebraicTopology.Reedy.Pair`.
The declarations in `CategoryTheory.MorphismProperty.WellOrder` are auxiliary API for
the Reedy factorization and lifting constructions; no model structure is assumed.
-/

public section

open CategoryTheory Limits MorphismProperty

universe w v u

namespace CategoryTheory.MorphismProperty.WellOrder

variable {J : Type w} [LinearOrder J] {C : Type u} [Category.{v} C]

/-- The strict initial segment of a diagram below `t`. -/
abbrev restriction (X : J ⥤ C) (t : J) : Set.Iio t ⥤ C :=
  (Set.principalSegIio t).monotone.functor ⋙ X

/-- The natural transformation induced on strict initial segments. -/
abbrev restrictionMap {S T : J ⥤ C} (φ : S ⟶ T) (t : J) :
    restriction S t ⟶ restriction T t :=
  Functor.whiskerLeft _ φ

/-- The strict initial segment as the latching indexing category. -/
-- The strict-prefix equivalence and its object lemmas compute through this functor.
@[expose]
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

/-- Recover a strict lower element from a latching index. -/
-- The strict-prefix equivalence and its object lemmas compute through this inverse.
@[expose]
def latchingIndexIioInverse (j : J) :
    (latchingIndex (⊤ : MorphismProperty J) j).FullSubcategory ⥤ Set.Iio j where
  obj f := ⟨f.obj.left, lt_of_le_of_ne (leOfHom f.obj.hom) (by
    intro h
    apply ((latchingIndex_iff (⊤ : MorphismProperty J) j _).1 f.property).2
    exact homOfLE_isIso_of_eq (leOfHom f.obj.hom) h)⟩
  map f := homOfLE (leOfHom f.hom.left)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

end CategoryTheory.MorphismProperty.WellOrder

namespace CategoryTheory.MorphismProperty

open WellOrder

variable {J : Type w} [LinearOrder J]

/-- The equivalence between the strict initial segment below `j` and the latching index category at
`j`. -/
-- Later latching-diagram statements need the object values of this equivalence.
@[expose]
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

/-- Recovering a strict-prefix element and reindexing it gives the original element. -/
@[simp]
lemma latchingIndexIioEquivalence_inverse_obj_functor_obj (j : J) (s : Set.Iio j) :
    (latchingIndexIioEquivalence j).inverse.obj
      ((latchingIndexIioEquivalence j).functor.obj s) = s := by
  apply Subtype.ext
  -- Compute the strict-prefix object functions on the underlying value.
  rfl

/-- Every latching index is the image of its recovered strict-prefix element. -/
@[simp]
lemma latchingIndexIioEquivalence_functor_obj_inverse_obj (j : J)
    (u : (latchingIndex (⊤ : MorphismProperty J) j).FullSubcategory) :
    (latchingIndexIioEquivalence j).functor.obj
      ((latchingIndexIioEquivalence j).inverse.obj u) = u := by
  ext
  -- Compute the two latching-index object functions.
  rfl

end CategoryTheory.MorphismProperty

namespace CategoryTheory.MorphismProperty.WellOrder

variable {J : Type w} [LinearOrder J]

/-- The strict interval below the top of `Set.Iic j` is the strict interval below `j`. -/
-- The closed-interval latching comparison computes through this order equivalence.
@[expose]
def iicTopIioEquiv (j : J) : Set.Iio j ≃o Set.Iio (⟨j, le_rfl⟩ : Set.Iic j) where
  toFun s := ⟨⟨s.val, s.property.le⟩, s.property⟩
  invFun s := ⟨s.val.val, s.property⟩
  left_inv _ := by
    -- Both interval maps preserve the underlying value.
    exact Subtype.ext rfl
  right_inv _ := by
    -- Both interval maps preserve the underlying value.
    exact Subtype.ext rfl
  map_rel_iff' := by
    -- Both interval maps preserve the underlying order relation.
    rfl

/-- Compare latching indices at the top of a closed interval and at its ambient stage. -/
-- The closed-interval latching-diagram statement needs the object values of this equivalence.
@[expose]
def iicTopLatchingEquivalence (j : J) :
    (latchingIndex (⊤ : MorphismProperty (Set.Iic j))
      (⟨j, le_rfl⟩ : Set.Iic j)).FullSubcategory ≌
    (latchingIndex (⊤ : MorphismProperty J) j).FullSubcategory :=
  ((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).symm.trans
    (iicTopIioEquiv j).symm.equivalence).trans (latchingIndexIioEquivalence j)

end CategoryTheory.MorphismProperty.WellOrder
