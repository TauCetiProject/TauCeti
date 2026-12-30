/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Inserter.Limits
public import Mathlib.CategoryTheory.Limits.Creates
public import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape

import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import TauCeti.CategoryTheory.Limits.Preserves.NatTrans

/-!
# Limits and colimits in inserters

The projection from the inserter of `F` and `G` creates every limit that `G` preserves and every
colimit that `F` preserves (`Inserter.projCreatesLimit`, `Inserter.projCreatesColimit`). These
limits are not assumed to exist. The lifted cones and their universal property are those of Robin
Carlier's `Mathlib/CategoryTheory/Inserter/Limits.lean`.

If both functors preserve limits of the given shape, the structure map of a limit
of objects with invertible structure maps is the comparison between two limits.
-/

public section

namespace CategoryTheory.Inserter

open Limits

section Creates

variable {C D J : Type*} [Category* C] [Category* D] [Category* J] {F G : C ⥤ D}

/-- The projection from the inserter of `F` and `G` creates every limit that `G` preserves. -/
noncomputable instance projCreatesLimit (K : J ⥤ Inserter F G)
    [PreservesLimit (K ⋙ proj F G) G] : CreatesLimit K (proj F G) :=
  createsLimitOfReflectsIso fun _ hc ↦
    { liftedCone := coneOfPreserves hc
      validLift := Cone.ext (Iso.refl _)
      makesLimit := isLimitConeOfPreserves hc }

/-- The projection from the inserter of `F` and `G` creates every colimit that `F` preserves. -/
noncomputable instance projCreatesColimit (K : J ⥤ Inserter F G)
    [PreservesColimit (K ⋙ proj F G) F] : CreatesColimit K (proj F G) :=
  createsColimitOfReflectsIso fun _ hc ↦
    { liftedCocone := coconeOfPreserves hc
      validLift := Cocone.ext (Iso.refl _)
      makesColimit := isColimitCoconeOfPreserves hc }

end Creates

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

end CategoryTheory.Inserter
