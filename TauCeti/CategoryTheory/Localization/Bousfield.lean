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
to a full subcategory as the localization at maps inducing bijections into its objects. These maps
are the ones that the reflection, viewed as an endofunctor, sends to isomorphisms
(`CategoryTheory.ObjectProperty.isLocal_iff_isIso_comp_ι_map`).

A left adjoint functor preserves local maps when its right adjoint preserves the objects that they
are local for (`CategoryTheory.Adjunction.isLocal_map`).
-/

public section

namespace CategoryTheory

/-- If the right adjoint `G` of `F` sends the objects satisfying `Q` to objects satisfying `P`, then
`F` sends the maps inducing bijections into the objects satisfying `P` to maps inducing bijections
into the objects satisfying `Q`. -/
theorem Adjunction.isLocal_map {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {G : D ⥤ C}
    (adj : F ⊣ G) {P : ObjectProperty C} {Q : ObjectProperty D} (hG : Q ≤ P.inverseImage G)
    {X Y : C} {f : X ⟶ Y} (hf : P.isLocal f) : Q.isLocal (F.map f) :=
  fun M hM ↦ (adj.map_comp_bijective_iff f M).2 (hf _ (hG _ hM))

namespace ObjectProperty

/-- For a left adjoint `L` of the inclusion of `P`, a map induces bijections into the objects
satisfying `P` exactly when the reflection `L ⋙ P.ι` sends it to an isomorphism. -/
theorem isLocal_iff_isIso_comp_ι_map {C : Type*} [Category* C] {P : ObjectProperty C}
    {L : C ⥤ P.FullSubcategory} (adj : L ⊣ P.ι) {X Y : C} (f : X ⟶ Y) :
    P.isLocal f ↔ IsIso ((L ⋙ P.ι).map f) := by
  have hι : P.ι.obj = FullSubcategory.obj := funext fun _ ↦ P.ι_obj
  have h := isLocal_iff_isIso_map adj f
  simp only [hι, P.range_fullSubcategory_obj, Set.mem_ofPred_eq] at h
  exact h.trans (isIso_iff_of_reflects_iso (L.map f) P.ι).symm

/-- The reflector to `P.FullSubcategory` is a localization at the maps inducing bijections into
the objects satisfying `P`. -/
instance isLocalization_leftAdjoint_isLocal {C : Type*} [Category* C] (P : ObjectProperty C)
    [P.ι.IsRightAdjoint] : P.ι.leftAdjoint.IsLocalization P.isLocal := by
  have hι : P.ι.obj = FullSubcategory.obj := funext fun _ ↦ P.ι_obj
  simpa only [hι, P.range_fullSubcategory_obj, Set.mem_ofPred_eq] using
    isLocalization_isLocal (Adjunction.ofIsRightAdjoint P.ι)

end ObjectProperty

end CategoryTheory
