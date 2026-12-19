/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Inserter.Limits
public import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape

/-!
# Invertible structure maps in limits of inserters

If both functors preserve limits of the given shape, the structure map of a limit
of objects with invertible structure maps is the comparison between two limits.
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
    have (j : J) : IsIso (p.diag.obj j).hom := p.prop_diag_obj j
    let K := p.diag ⋙ Inserter.proj F G
    let e : K ⋙ F ≅ K ⋙ G :=
      NatIso.ofComponents (fun j ↦ asIso (p.diag.obj j).hom) (fun f ↦ Inserter.comm (p.diag.map f))
    let hc := isLimitOfPreserves (Inserter.proj F G) p.isLimit
    let hF := isLimitOfPreserves F hc
    let hG := isLimitOfPreserves G hc
    have he : E.hom = (hF.conePointsIsoOfNatIso hG e).hom := by
      apply hG.hom_ext
      intro j
      rw [IsLimit.conePointsIsoOfNatIso_hom_comp]
      exact (Inserter.comm (p.π.app j)).symm
    simpa only [he] using (inferInstance : IsIso (hF.conePointsIsoOfNatIso hG e).hom)

end CategoryTheory.Inserter
