/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Filtered.Final

/-!
# Filtered colimits over undercategories

Separate bounds on the object and morphism universes make an undercategory small.
Colimits indexed by this undercategory are preserved by functors preserving small
filtered colimits.
-/

public section

universe u v w

namespace CategoryTheory

variable {J : Type v} [Category.{w} J] [UnivLE.{v, u}] [UnivLE.{w, u}]

/-- An undercategory is small in any universe bounding both objects and morphisms. -/
instance small_under_of_univLE (i : J) : Small.{u} (Under i) :=
  inferInstanceAs (Small.{u} (StructuredArrow i (𝟭 J)))

/-- An undercategory is essentially small in any universe bounding both objects and morphisms. -/
instance essentiallySmall_under_of_univLE (i : J) : EssentiallySmall.{u} (Under i) :=
  @essentiallySmall_of_small_of_locallySmall (Under i) _ inferInstance
    (locallySmall_of_univLE (Under i))

namespace Limits

/-- A functor preserving small filtered colimits preserves colimits over the undercategory of a
filtered category with object and morphism universes bounded by the filtered-colimit universe. -/
theorem preservesColimitsOfShape_under_of_univLE
    {C E : Type*} [Category* C] [Category* E] [IsFiltered J] (i : J) (F : C ⥤ E)
    [PreservesFilteredColimitsOfSize.{u, u} F] : PreservesColimitsOfShape (Under i) F := by
  let e := Shrink.equivalence.{u} (Under i)
  let : IsFiltered (Shrink.{u} (Under i)) := IsFiltered.of_equivalence e
  let : PreservesFilteredColimitsOfSize.{w, u} F :=
    preservesFilteredColimitsOfSize_of_univLE.{u, u, w, u} F
  exact preservesColimitsOfShape_of_equiv e.symm F

end Limits

end CategoryTheory
