/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors.
-/
module

public import TauCeti.CategoryTheory.DG.Opposite.Functor
public import TauCeti.CategoryTheory.DG.Functor.Category
public import TauCeti.CategoryTheory.DG.CochainComplex.Basic
public import TauCeti.CategoryTheory.DG.TensorProduct
public import Mathlib.CategoryTheory.Enriched.EnrichedCat

/-!
# Differential graded modules over differential graded categories

A right differential graded module over a small DG category `C` is a DG functor
`Cᵒᵖ ⥤ Ch(R)`.  This is the categorical version of a right DG module over a DG algebra.  Left
modules are DG functors `C ⥤ Ch(R)`.

The category of DG functors is already a DG category in
`TauCeti.CategoryTheory.DG.Functor.Category`.  This file gives the module terminology and the
first functorial operation on these modules.  Restriction along a DG functor is precomposition
with its opposite.

The extension, tensor product and internal-Hom constructions are deliberately left for the next
part of the DG-module development.  Keeping restriction independent makes it available for
derived restriction and for the one-object comparison without choosing a coend presentation.

## Main definitions

* `TauCeti.DGRightModule` and `TauCeti.DGLeftModule` are the right and left module types.
* `TauCeti.DGRightModule.restrict` is restriction along a DG functor.

## References

* B. Keller, *Deriving DG categories*, Sections 1 and 2.
* V. Drinfeld, *DG quotients of DG categories*, Section 2.
-/

public section

open CategoryTheory Opposite

namespace TauCeti

universe v

variable (R : Type v) [CommRing R]

/-- The DG category of cochain complexes of `R`-modules used as module values. -/
abbrev Ch (R : Type v) [CommRing R] := CochainComplex (ModuleCat.{v} R) ℤ

/-- A right DG module over `C`, namely a DG functor from `Cᵒᵖ` to complexes of `R`-modules. -/
abbrev DGRightModule (C : Type v) [DGCategory R C] := DGFunctor R Cᵒᵖ (Ch R)

/-- A left DG module over `C`, namely a DG functor from `C` to complexes of `R`-modules. -/
abbrev DGLeftModule (C : Type v) [DGCategory R C] := DGFunctor R C (Ch R)

namespace DGRightModule

variable {R} {C D : Type v} [DGCategory R C] [DGCategory R D]

/-- Restrict a right DG module along a DG functor `F : C ⥤ D`.

The opposite DG functor `Fᵒᵖ : Cᵒᵖ ⥤ Dᵒᵖ` is precomposed with the module. -/
@[expose] noncomputable def restrict (F : DGFunctor R C D) (M : DGRightModule R D) : DGRightModule R C :=
  ⟨F.toEnrichedFunctor.op.comp (Ch R) M.toEnrichedFunctor⟩

/-- The object map of restriction is precomposition with the opposite DG functor. -/
theorem restrict_toEnrichedFunctor (F : DGFunctor R C D) (M : DGRightModule R D) :
    (restrict F M).toEnrichedFunctor = F.toEnrichedFunctor.op.comp (Ch R) M.toEnrichedFunctor :=
  rfl

/-- Restriction evaluates a module by applying it to `Fᵒᵖ`. -/
theorem restrict_obj (F : DGFunctor R C D) (M : DGRightModule R D) (X : Cᵒᵖ) :
    (restrict F M).toEnrichedFunctor.obj X = M.toEnrichedFunctor.obj (op (F.toEnrichedFunctor.obj X.unop)) :=
  rfl

end DGRightModule

namespace DGLeftModule

variable {R} {C D : Type v} [DGCategory R C] [DGCategory R D]

/-- Restrict a left DG module along a DG functor by precomposition. -/
@[expose] noncomputable def restrict (F : DGFunctor R C D) (M : DGLeftModule R D) : DGLeftModule R C :=
  ⟨F.toEnrichedFunctor.comp (Ch R) M.toEnrichedFunctor⟩

/-- The underlying enriched functor of left-module restriction. -/
theorem restrict_toEnrichedFunctor (F : DGFunctor R C D) (M : DGLeftModule R D) :
    (restrict F M).toEnrichedFunctor = F.toEnrichedFunctor.comp (Ch R) M.toEnrichedFunctor :=
  rfl

/-- Left-module restriction evaluates by applying the module to `F`. -/
theorem restrict_obj (F : DGFunctor R C D) (M : DGLeftModule R D) (X : C) :
    (restrict F M).toEnrichedFunctor.obj X = M.toEnrichedFunctor.obj (F.toEnrichedFunctor.obj X) :=
  rfl

end DGLeftModule

end TauCeti
