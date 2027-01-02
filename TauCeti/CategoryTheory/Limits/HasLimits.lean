/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.HasLimits

/-!
# Limit and colimit identities

Composition of the maps between chosen limits, and computation identities for the adjunction
between colimits and constant diagrams.
-/

public section

namespace CategoryTheory.Limits

open CategoryTheory Category

universe vJ uJ vC uC

variable {J : Type uJ} [Category.{vJ} J]
variable {C : Type uC} [Category.{vC} C]

/-- The map between limits induced by a composite is the composite of the induced maps. Only the
limits of the three diagrams have to exist. -/
@[reassoc (attr := simp)]
lemma limMap_comp_limMap {F G H : J ⥤ C} [HasLimit F] [HasLimit G] [HasLimit H] (α : F ⟶ G)
    (β : G ⟶ H) : limMap α ≫ limMap β = limMap (α ≫ β) :=
  limit.hom_ext fun j ↦ by simp

variable [HasColimitsOfShape J C]

/-- The ordinary colimit unit composed with the constant image of a cocone's induced map is the
cocone itself. -/
@[reassoc (attr := simp)]
lemma colimConstAdj_unit_comp_const_map_desc {F : J ⥤ C} (c : Cocone F) :
    (colimConstAdj (J := J) (C := C)).unit.app F ≫
      (Functor.const J).map (colimit.desc F c) = c.ι := by
  ext j
  exact colimit.ι_desc c j

end CategoryTheory.Limits
