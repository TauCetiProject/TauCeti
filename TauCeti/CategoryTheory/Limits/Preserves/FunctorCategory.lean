/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Exact limits and finite-colimit preservation in functor categories

A limit of finite-colimit-preserving functors preserves finite colimits if the
target has exact limits of the given shape.
-/

public section

open CategoryTheory

namespace CategoryTheory.Limits

/-- If limits of the given shape commute with finite colimits in the target,
the vertex of a limiting cone of finite-colimit-preserving functors also
preserves finite colimits. -/
theorem IsLimit.preservesFiniteColimits {B D I : Type*}
    [Category* B] [Category* D] [Category* I]
    [HasLimitsOfShape I D] [HasExactLimitsOfShape I D]
    {K : I ⥤ B ⥤ D} {t : Cone K} (ht : IsLimit t)
    (h : ∀ i, PreservesFiniteColimits (K.obj i)) : PreservesFiniteColimits t.pt := by
  have : PreservesFiniteColimits K.flip := preservesFiniteColimits_of_evaluation _ h
  let e := ht.conePointUniqueUpToIso (limit.isLimit K) ≪≫ limitIsoFlipCompLim K
  exact preservesFiniteColimits_of_natIso e.symm

end CategoryTheory.Limits
