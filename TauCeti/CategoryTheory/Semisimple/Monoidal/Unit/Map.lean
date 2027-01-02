/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Semisimple.Monoidal.Unit
import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# The action of a monoidal functor on unit constituents

Let `F : C ⥤ D` be a faithful monoidal functor between monoidal categories with zero morphisms, and
suppose that `F` sends simple objects to simple objects. Then `F` preserves the relation "`U` is a
constituent of `S ⊗ T`" between simple classes, in the form of a nonzero morphism `U ⟶ S ⊗ T`
(`TauCeti.SimpleClasses.exists_map_hom_ne_zero`). So it sends unit constituents to unit
constituents, and it preserves left and right units of simple classes. `F` is not assumed to
preserve zero morphisms: a faithful functor reflects them, and only this is used. These results
assume no object to be semisimple.

The chosen left and right units of a simple class exist if the category is preadditive with kernels,
its tensor unit is semisimple and its tensor product is additive in each variable. The comparison of
these choices for `S` and for its image (`TauCeti.SimpleClasses.leftUnit_map` and
`TauCeti.SimpleClasses.rightUnit_map`) assumes this for both categories.

## Main declarations

* `TauCeti.UnitConstituent.map`: the action of `F` on unit constituents, and
  `TauCeti.UnitConstituent.map_ofHom`: its value on the class of a simple object;
* `TauCeti.SimpleClasses.IsLeftUnit.map` and `TauCeti.SimpleClasses.IsRightUnit.map`: `F` preserves
  left and right units;
* `TauCeti.SimpleClasses.leftUnit_map` and `TauCeti.SimpleClasses.rightUnit_map`: `F`
  commutes with the choice of the left and the right unit, under the additional assumptions above.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace TauCeti

section Map

variable {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v₃} E] [HasZeroMorphisms E] [MonoidalCategory E]

namespace UnitConstituent

/-- The image of a unit constituent under a faithful monoidal functor which sends simple objects to
simple objects. -/
def map (K : UnitConstituent C) (F : C ⥤ D) [F.Monoidal] [F.Faithful]
    (hF : ∀ (X : C) [Simple X], Simple (F.obj X)) : UnitConstituent D where
  toSimpleClass := K.toSimpleClass.map F hF
  exists_hom_ne_zero :=
    have ⟨j, hj⟩ := K.exists_hom_ne_zero
    ⟨(K.toSimpleClass.mapReprIso F hF).hom ≫ F.map j ≫ (Functor.Monoidal.εIso F).inv,
      fun h ↦ hj <| F.eq_zero_of_map_eq_zero <|
        zero_of_comp_mono (Functor.Monoidal.εIso F).inv (zero_of_epi_comp _ h)⟩

/-- The simple class of the image of a unit constituent is the image of its simple class. -/
@[simp]
theorem map_toSimpleClass (K : UnitConstituent C) (F : C ⥤ D) [F.Monoidal] [F.Faithful]
    (hF : ∀ (X : C) [Simple X], Simple (F.obj X)) :
    (K.map F hF).toSimpleClass = K.toSimpleClass.map F hF := (rfl)

/-- The image of the unit constituent of a simple object `X` with a nonzero morphism `j : X ⟶ 𝟙_ C`
is the unit constituent of `F.obj X`, with the morphism `F.map j` followed by the inverse of the
unit isomorphism of `F`. -/
@[simp]
theorem map_ofHom {X : C} [Simple X] (j : X ⟶ 𝟙_ C) (hj : j ≠ 0) (F : C ⥤ D) [F.Monoidal]
    [F.Faithful] (hF : ∀ (X : C) [Simple X], Simple (F.obj X)) :
    (ofHom j hj).map F hF =
      @ofHom D _ _ _ (F.obj X) (hF X) (F.map j ≫ (Functor.Monoidal.εIso F).inv) (by
        exact fun h ↦ hj <| F.eq_zero_of_map_eq_zero <|
          zero_of_comp_mono (Functor.Monoidal.εIso F).inv h) := by
  ext1
  rw [map_toSimpleClass, ofHom_toSimpleClass, SimpleClasses.map_classOf, ofHom_toSimpleClass]

/-- Two functors have the same action on a unit constituent if they send its representative to
isomorphic objects. Neither naturality nor compatibility with the monoidal structures is needed. -/
theorem map_congr (K : UnitConstituent C) {F G : C ⥤ D} [F.Monoidal] [F.Faithful] [G.Monoidal]
    [G.Faithful] (i : F.obj K.repr ≅ G.obj K.repr)
    (hF : ∀ (X : C) [Simple X], Simple (F.obj X)) (hG : ∀ (X : C) [Simple X], Simple (G.obj X)) :
    K.map F hF = K.map G hG :=
  UnitConstituent.ext (K.toSimpleClass.map_congr i hF hG)

/-- The identity functor acts trivially on unit constituents. -/
@[simp]
theorem map_id (K : UnitConstituent C) (h : ∀ (X : C) [Simple X], Simple ((𝟭 C).obj X)) :
    K.map (𝟭 C) h = K :=
  UnitConstituent.ext (K.toSimpleClass.map_id h)

/-- The action of a composite functor on unit constituents is the composite of the actions. -/
@[simp]
theorem map_map (K : UnitConstituent C) (F : C ⥤ D) [F.Monoidal] [F.Faithful] (G : D ⥤ E)
    [G.Monoidal] [G.Faithful] (hF : ∀ (X : C) [Simple X], Simple (F.obj X))
    (hG : ∀ (X : D) [Simple X], Simple (G.obj X)) :
    (K.map F hF).map G hG = K.map (F ⋙ G) fun X _ ↦ have := hF X; hG (F.obj X) :=
  UnitConstituent.ext (K.toSimpleClass.map_map F G hF hG)

omit [HasZeroMorphisms D] [MonoidalCategory D] in
/-- The functor of an equivalence followed by its inverse acts trivially on unit constituents, for
any monoidal structure on the composite. With `TauCeti.UnitConstituent.map_map` this cancels the
actions of the two functors, if both are monoidal. -/
@[simp]
theorem map_functor_comp_inverse (K : UnitConstituent C) (e : C ≌ D)
    [(e.functor ⋙ e.inverse).Monoidal]
    (h : ∀ (X : C) [Simple X], Simple ((e.functor ⋙ e.inverse).obj X)) :
    K.map (e.functor ⋙ e.inverse) h = K :=
  UnitConstituent.ext (K.toSimpleClass.map_functor_comp_inverse e h)

omit [HasZeroMorphisms C] [MonoidalCategory C] in
/-- The inverse of an equivalence followed by its functor acts trivially on unit constituents, for
any monoidal structure on the composite. With `TauCeti.UnitConstituent.map_map` this cancels the
actions of the two functors, if both are monoidal. -/
@[simp]
theorem map_inverse_comp_functor (L : UnitConstituent D) (e : C ≌ D)
    [(e.inverse ⋙ e.functor).Monoidal]
    (h : ∀ (X : D) [Simple X], Simple ((e.inverse ⋙ e.functor).obj X)) :
    L.map (e.inverse ⋙ e.functor) h = L :=
  UnitConstituent.ext (L.toSimpleClass.map_inverse_comp_functor e h)

end UnitConstituent

namespace SimpleClasses

variable {S : SimpleClasses C} {K : UnitConstituent C}

/-- A faithful monoidal functor which sends simple objects to simple objects preserves left units
of simple classes. -/
theorem IsLeftUnit.map (h : IsLeftUnit K S) (F : C ⥤ D) [F.Monoidal] [F.Faithful]
    (hF : ∀ (X : C) [Simple X], Simple (F.obj X)) : IsLeftUnit (K.map F hF) (S.map F hF) :=
  have ⟨_, ha⟩ := isLeftUnit_iff.1 h
  isLeftUnit_iff.2 (exists_map_hom_ne_zero F hF ha)

/-- A faithful monoidal functor which sends simple objects to simple objects preserves right units
of simple classes. -/
theorem IsRightUnit.map (h : IsRightUnit S K) (F : C ⥤ D) [F.Monoidal] [F.Faithful]
    (hF : ∀ (X : C) [Simple X], Simple (F.obj X)) : IsRightUnit (S.map F hF) (K.map F hF) :=
  have ⟨_, ha⟩ := isRightUnit_iff.1 h
  isRightUnit_iff.2 (exists_map_hom_ne_zero F hF ha)

end SimpleClasses

end Map

namespace SimpleClasses

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasKernels C] [MonoidalCategory C]
  [MonoidalPreadditive C] {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasKernels D]
  [MonoidalCategory D] [MonoidalPreadditive D]

/-- Suppose that `C` and `D` are preadditive with kernels, that their tensor units are semisimple
and that their tensor products are additive in each variable. A faithful monoidal functor which
sends simple objects to simple objects sends the left unit of a simple class to the left unit of its
image. -/
theorem leftUnit_map (h1 : IsSemisimpleObject (𝟙_ C)) (h1' : IsSemisimpleObject (𝟙_ D))
    (S : SimpleClasses C) (F : C ⥤ D) [F.Monoidal] [F.Faithful]
    (hF : ∀ (X : C) [Simple X], Simple (F.obj X)) :
    (S.map F hF).leftUnit h1' = (S.leftUnit h1).map F hF :=
  ((S.isLeftUnit_leftUnit h1).map F hF).leftUnit_eq h1'

/-- Suppose that `C` and `D` are preadditive with kernels, that their tensor units are semisimple
and that their tensor products are additive in each variable. A faithful monoidal functor which
sends simple objects to simple objects sends the right unit of a simple class to the right unit of
its image. -/
theorem rightUnit_map (h1 : IsSemisimpleObject (𝟙_ C)) (h1' : IsSemisimpleObject (𝟙_ D))
    (S : SimpleClasses C) (F : C ⥤ D) [F.Monoidal] [F.Faithful]
    (hF : ∀ (X : C) [Simple X], Simple (F.obj X)) :
    (S.map F hF).rightUnit h1' = (S.rightUnit h1).map F hF :=
  ((S.isRightUnit_rightUnit h1).map F hF).rightUnit_eq h1'

end SimpleClasses

end TauCeti
