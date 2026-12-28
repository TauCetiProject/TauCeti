/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Inserter.Limits
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape

import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import TauCeti.CategoryTheory.Limits.Preserves.NatTrans

/-!
# Invertible structure maps in limits and colimits of inserters

If both functors preserve limits of the given shape, the structure map of a limit
of objects with invertible structure maps is the comparison between two limits, hence
invertible. The same holds for colimits.
-/

public section

namespace CategoryTheory.Inserter

open Limits

/-- The property that the structure map of an inserter object is an isomorphism
is stable under limits preserved by both functors. -/
theorem isClosedUnderLimitsOfShape_isIso_hom {C D J : Type*}
    [Category C] [Category D] [Category J]
    (F G : C ⥤ D) [HasLimitsOfShape J C] [PreservesLimitsOfShape J F]
    [PreservesLimitsOfShape J G] :
    ObjectProperty.IsClosedUnderLimitsOfShape (fun E : Inserter F G ↦ IsIso E.hom) J where
  limitsOfShape_le E h := by
    obtain ⟨p⟩ := h
    have := preservesLimitsOfShape_of_equiv (opOpEquivalence J).symm (Inserter.proj F G ⋙ F)
    have := preservesLimitsOfShape_of_equiv (opOpEquivalence J).symm (Inserter.proj F G ⋙ G)
    have := preservesColimit_op p.diag.op (Inserter.proj F G ⋙ F)
    have := preservesColimit_op p.diag.op (Inserter.proj F G ⋙ G)
    apply (isIso_op_iff E.hom).mp
    refine TauCeti.isIso_app_coconePt_of_forall_isIso_app (NatTrans.op (Inserter.τ F G))
      p.isLimit.op ?_
    exact fun j ↦ (isIso_op_iff (p.diag.obj j.unop).hom).mpr (p.prop_diag_obj j.unop)

/-- The property that the structure map of an inserter object is an isomorphism
is stable under colimits preserved by both functors. -/
theorem isClosedUnderColimitsOfShape_isIso_hom {C D J : Type*}
    [Category C] [Category D] [Category J]
    (F G : C ⥤ D) [HasColimitsOfShape J C] [PreservesColimitsOfShape J F]
    [PreservesColimitsOfShape J G] :
    ObjectProperty.IsClosedUnderColimitsOfShape (fun E : Inserter F G ↦ IsIso E.hom) J where
  colimitsOfShape_le _ := fun ⟨p⟩ ↦
    TauCeti.isIso_app_coconePt_of_forall_isIso_app (Inserter.τ F G) p.isColimit p.prop_diag_obj

end CategoryTheory.Inserter
