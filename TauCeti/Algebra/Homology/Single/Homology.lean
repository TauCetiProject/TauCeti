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
from the complex with `X` in degree `i`. This file proves that it is an epimorphism on homology in
degree `i` if `X` maps epimorphically to the cycles
(`HomologicalComplex.epi_homologyMap_mkHomFromSingle`). It is used to cover the homology of a
complex by objects of a generating class.
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
  {ι : Type*} [DecidableEq ι] {c : ComplexShape ι}

/-- A morphism `(single C c i).obj X ⟶ K` given by an epimorphism from `X` to the cycles of `K` in
degree `i` is an epimorphism on homology in degree `i`. -/
theorem epi_homologyMap_mkHomFromSingle (K : HomologicalComplex C c)
    {i : ι} [K.HasHomology i] {X : C} (φ : X ⟶ K.cycles i) [Epi φ] :
    Epi (homologyMap (mkHomFromSingle (φ ≫ K.iCycles i) (by simp)) i) := by
  have h : (singleObjCyclesSelfIso c i X).inv ≫
      cyclesMap (mkHomFromSingle (φ ≫ K.iCycles i) (by simp)) i = φ := by
    simp [← cancel_mono (K.iCycles i)]
  have h' : (singleObjHomologySelfIso c i X).inv ≫
      homologyMap (mkHomFromSingle (φ ≫ K.iCycles i) (by simp)) i = φ ≫ K.homologyπ i := by
    rw [← singleObjCyclesSelfIso_inv_homologyπ, Category.assoc, homologyπ_naturality,
      reassoc_of% h]
  rw [← epi_comp_iff_of_epi (singleObjHomologySelfIso c i X).inv, h']
  infer_instance

end HomologicalComplex
