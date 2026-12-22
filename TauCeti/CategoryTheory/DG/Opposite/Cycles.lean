/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DG.HomotopyCategory
public import TauCeti.CategoryTheory.DG.Opposite.Basic

/-!
# Cycles in opposite differential graded categories

A closed degree-zero morphism in a differential graded category remains closed when its source
and target are reversed in the opposite category.
-/

public section

open CategoryTheory Opposite

namespace TauCeti

universe v u

variable {R : Type v} [CommRing R] {C : Type u} [DGCategory R C]

/-- A closed degree-zero morphism, regarded as a morphism in the opposite DG category. -/
def opDGCycle {X Y : C} (f : dgCycles R X Y) : dgCycles R (op Y) (op X) :=
  ⟨f.val, by simpa only [mem_dgCycles, dgDifferential_op] using f.property⟩

/-- Taking the opposite of a cycle preserves its underlying degree-zero morphism. -/
@[simp]
theorem opDGCycle_val {X Y : C} (f : dgCycles R X Y) : (opDGCycle f).val = f.val :=
  by simp only [opDGCycle]

end TauCeti
