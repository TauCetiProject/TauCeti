/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.Bousfield

import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Localization at a reflective object property

`CategoryTheory.ObjectProperty.isLocalization_leftAdjoint_isLocal` identifies the reflector
to a full subcategory as the localization at maps inducing bijections into its objects.
-/

public section

namespace CategoryTheory.ObjectProperty

/-- The reflector to `P.FullSubcategory` is a localization at the maps inducing bijections into
the objects satisfying `P`. -/
instance isLocalization_leftAdjoint_isLocal {C : Type*} [Category* C] (P : ObjectProperty C)
    [P.ι.IsRightAdjoint] : P.ι.leftAdjoint.IsLocalization P.isLocal := by
  have hι : P.ι.obj = FullSubcategory.obj := funext fun _ ↦ P.ι_obj
  simpa only [hι, P.range_fullSubcategory_obj, Set.mem_ofPred_eq] using
    isLocalization_isLocal (Adjunction.ofIsRightAdjoint P.ι)

end CategoryTheory.ObjectProperty
