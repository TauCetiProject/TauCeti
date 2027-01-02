/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.CochainComplexPlus
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
public import TauCeti.CategoryTheory.Shift.ShiftedHom

/-!
# Cocycles of bounded below complexes

For bounded below cochain complexes in a preadditive category, a cocycle of any integer degree
defines a shifted morphism in the bounded below category. Its image under the inclusion is
the shifted morphism given by `CochainComplex.HomComplex.Cocycle.equivHomShift`.
-/

public section

open CategoryTheory CochainComplex.HomComplex

namespace CochainComplex.Plus

variable {C : Type*} [Category* C] [Preadditive C] (K L : Plus C) {i : ℤ}

/-- The shifted morphism of bounded below complexes associated to a cocycle. -/
noncomputable def homOfCocycle (z : Cocycle K.obj L.obj i) : ShiftedHom K L i :=
  ShiftedHom.preimage (G := ι C) (Cocycle.equivHomShift.symm z) (fullyFaithfulι C)

/-- Including the shifted morphism of a cocycle recovers its unbounded representative. -/
@[simp]
lemma homOfCocycle_map_ι (z : Cocycle K.obj L.obj i) :
    (homOfCocycle K L z).map (ι C) = Cocycle.equivHomShift.symm z :=
  -- `(ι C).obj K` is `K.obj`.
  ShiftedHom.map_preimage _ _

end CochainComplex.Plus
