/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Morphisms from single complexes on homology

A morphism from an object `X` to the cycles of a complex `K` in degree `i` gives a morphism to `K`
from the complex with `X` in degree `i`. The induced map on cycles is the original map
under the canonical identification
(`HomologicalComplex.singleObjCyclesSelfIso_inv_comp_cyclesMap_mkHomFromSingle`).
The morphism is an epimorphism on homology in degree `i` if `X` maps epimorphically to the cycles
(`HomologicalComplex.epi_homologyMap_mkHomFromSingle`). It is used to cover the homology of a
complex by objects of a generating class.
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
  {ι : Type*} [DecidableEq ι] {c : ComplexShape ι}

/-- The morphism from the single complex associated to a map to cycles induces the given map
on cycles after identifying the cycles of the single complex with its sole object. -/
theorem singleObjCyclesSelfIso_inv_comp_cyclesMap_mkHomFromSingle (K : HomologicalComplex C c)
    {i : ι} [K.HasHomology i] {X : C} (φ : X ⟶ K.cycles i) :
    (singleObjCyclesSelfIso c i X).inv ≫
      cyclesMap (mkHomFromSingle (φ ≫ K.iCycles i) (by simp)) i = φ := by
  simp [← cancel_mono (K.iCycles i)]

/-- A morphism `(single C c i).obj X ⟶ K` given by an epimorphism from `X` to the cycles of `K` in
degree `i` is an epimorphism on homology in degree `i`. -/
theorem epi_homologyMap_mkHomFromSingle (K : HomologicalComplex C c)
    {i : ι} [K.HasHomology i] {X : C} (φ : X ⟶ K.cycles i) [Epi φ] :
    Epi (homologyMap (mkHomFromSingle (φ ≫ K.iCycles i) (by simp)) i) := by
  have h := singleObjCyclesSelfIso_inv_comp_cyclesMap_mkHomFromSingle K φ
  exact ShortComplex.epi_homologyMap_of_epi_cyclesMap' _ (epi_of_epi_fac h)

end HomologicalComplex
