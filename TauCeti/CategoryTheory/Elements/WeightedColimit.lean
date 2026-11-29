/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Limits.HasLimits

/-!
# Colimits weighted by functors to types

A type-valued weight on a category indexes the colimit of a presheaf by the
opposite of its category of elements. The construction is functorial in the weight.
-/

public section

open CategoryTheory Limits Opposite

namespace CategoryTheory.Functor.Elements

universe w

section WeightedColimits

variable {C : Type*} [Category* C] {A : Type*} [Category* A]
  (P : Cᵒᵖ ⥤ A) [∀ W : C ⥤ Type w, HasColimit ((π W).op ⋙ P)]

/-- A map of weights induces the colimit map obtained by whiskering the
target cocone by its functor of elements. -/
noncomputable def colimitWithWeightMap {W W' : C ⥤ Type w} (f : W ⟶ W') :
    colimit ((π W).op ⋙ P) ⟶ colimit ((π W').op ⋙ P) :=
  colimit.desc ((π W).op ⋙ P) ((colimit.cocone ((π W').op ⋙ P)).whisker f.mapElements.op)

/-- The colimit against a covariant weight, functorial in the weight. -/
noncomputable abbrev colimitWithWeight : (C ⥤ Type w) ⥤ A where
  obj W := colimit ((π W).op ⋙ P)
  map f := colimitWithWeightMap P f
  map_id W := by
    apply colimit.hom_ext
    intro a
    simp [colimitWithWeightMap]
    rfl
  map_comp f g := by
    apply colimit.hom_ext
    intro a
    simp [colimitWithWeightMap]
    rfl

/-- A weight map sends each colimit injection to the injection indexed by its image. -/
@[reassoc (attr := simp)]
theorem ι_colimitWithWeight_map {W W' : C ⥤ Type w} (f : W ⟶ W') (a : W.Elementsᵒᵖ) :
    colimit.ι ((π W).op ⋙ P) a ≫ (colimitWithWeight P).map f =
      colimit.ι ((π W').op ⋙ P) (f.mapElements.op.obj a) := by
  exact colimit.ι_desc _ _

end WeightedColimits

end CategoryTheory.Functor.Elements
