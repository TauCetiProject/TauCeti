/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Morphisms from single complexes on cycles

For any chain map from a complex concentrated in degree `i`, the induced map on cycles
is the lift of its component in degree `i` after identifying the source with its sole object
(`HomologicalComplex.singleObjCyclesSelfIso_inv_comp_cyclesMap`).

A morphism from an object `X` to the cycles of a complex `K` in degree `i` gives a morphism to `K`
from the complex with `X` in degree `i`. The induced map on cycles is the original map
under the canonical identification
(`HomologicalComplex.singleObjCyclesSelfIso_inv_comp_cyclesMap_mkHomFromSingle`).
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
  {ι : Type*} [DecidableEq ι] {c : ComplexShape ι}

/-- The map on cycles induced by a chain map from a single complex is the lift of
its component in the supporting degree, after identifying the source cycles with `X`. -/
@[reassoc]
theorem singleObjCyclesSelfIso_inv_comp_cyclesMap {K : HomologicalComplex C c}
    {i : ι} [K.HasHomology i] {X : C} (g : (single C c i).obj X ⟶ K)
    (j : ι) (hj : c.next i = j) :
    (singleObjCyclesSelfIso c i X).inv ≫ cyclesMap g i =
      K.liftCycles ((singleObjXSelf c i X).inv ≫ g.f i) j hj (by simp) := by
  simp [← cancel_mono (K.iCycles i)]

/-- The morphism from the single complex associated to a map to cycles induces the given map
on cycles after identifying the cycles of the single complex with its sole object. -/
@[reassoc (attr := simp)]
theorem singleObjCyclesSelfIso_inv_comp_cyclesMap_mkHomFromSingle (K : HomologicalComplex C c)
    {i : ι} [K.HasHomology i] {X : C} (φ : X ⟶ K.cycles i) :
    (singleObjCyclesSelfIso c i X).inv ≫
      cyclesMap (mkHomFromSingle (φ ≫ K.iCycles i) (by simp)) i = φ := by
  rw [singleObjCyclesSelfIso_inv_comp_cyclesMap _ _ rfl]
  simp [← cancel_mono (K.iCycles i)]

end HomologicalComplex
