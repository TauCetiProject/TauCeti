/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.Quotient

/-!
# Coideals of a coalgebra

This file complements Mathlib's coideals and quotient coalgebras
(`Mathlib.RingTheory.Coalgebra.Quotient`).

## Main results

* `Submodule.isCoideal_bot`: the zero submodule of a coalgebra is a coideal.
-/

public section

/-- The zero submodule is a coideal. -/
instance Submodule.isCoideal_bot {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C]
    [CoalgebraStruct R C] : (⊥ : Submodule R C).IsCoideal where
  counit_eq_zero x hx := by rw [(mem_bot R).mp hx, map_zero]
  map_mkQ_comul_eq_zero x hx := by rw [(mem_bot R).mp hx, map_zero, map_zero]
