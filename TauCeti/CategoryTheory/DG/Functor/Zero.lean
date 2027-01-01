/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DG.CochainComplex.Basic
public import TauCeti.CategoryTheory.DG.HomotopyCategory
public import TauCeti.CategoryTheory.DG.Functor.Category

/-!
# Zero objects for DG functors to complexes

The constant zero complex has zero identity even before passing to homotopy classes.
This gives a zero object that survives localization, in particular for right DG modules.
-/

public section

noncomputable section

open CategoryTheory Limits
open scoped ZeroObject

namespace TauCeti

universe v u

variable (R : Type v) [CommRing R] {C : Type v} [DGCategory R C]

variable {A : Type u} [Category.{v} A] [Preadditive A] [Linear R A] [HasZeroObject A]

/-- The constant zero complex gives a zero object of the homotopy category of DG functors. -/
instance DGFunctor.hasZeroObject_homotopyCategory :
    HasZeroObject (DGHomotopyCategory R (DGFunctor R C (CochainComplex A ℤ))) := by
  have hz : dgId R (0 : CochainComplex A ℤ) = 0 := by
    rw [dgId_linearHomComplex, id_zero, CochainComplex.HomComplex.Cochain.ofHom_zero]
  let Z : DGFunctor R C (CochainComplex A ℤ) :=
    ⟨EnrichedFunctor.ofDGMap (R := R) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ _ ↦ by simp) (fun _ ↦ hz.symm) (fun _ _ _ ↦ by simp)⟩
  have h : dgId R Z = 0 := DGFunctor.dgHom_ext R fun X ↦ by
    rw [DGFunctor.dgApp_dgId, map_zero]
    exact hz
  apply IsZero.hasZeroObject (X := DGHomotopyCategory.of R Z)
  rw [DGHomotopyCategory.isZero_of_iff_dgId_mem_dgBoundaries, h]
  exact Submodule.zero_mem _

end TauCeti
