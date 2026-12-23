/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.NumberTheory.NumberField.Global.Places.ProductFormulaFamily

/-!
# Tests of the axioms of Artin and Whaples

* `ℚ` is a global field, as a number field.
* The real and the `3`-adic absolute values of `ℚ` satisfy Axiom 2.
* A finite field is not a global field: the product formula holds vacuously for the empty family,
  but a global field is infinite.
* `ℚ` has characteristic zero, so it has an archimedean place.
-/

public section

open TauCeti

namespace TauCeti.Examples.GlobalField

/-- **Check.** `ℚ` is a global field. -/
example : IsGlobalField ℚ :=
  inferInstance

/-- **Check.** The real absolute value of `ℚ` and the `3`-adic one satisfy Axiom 2. -/
example : Rat.AbsoluteValue.real.SatisfiesAxiomTwo ∧
    (Rat.AbsoluteValue.padic 3).SatisfiesAxiomTwo :=
  ⟨Rat.AbsoluteValue.satisfiesAxiomTwo_real, Rat.AbsoluteValue.satisfiesAxiomTwo_padic 3⟩

/-- **Check.** The finite field `ZMod 3` is not a global field. -/
example : ¬ IsGlobalField (ZMod 3) := fun _ ↦
  not_finite (ZMod 3)

/-- **Check.** `ℚ` has an archimedean place. -/
example : ∃ w : Field.Place ℚ, w.IsArchimedean :=
  IsGlobalField.charZero_iff_exists_isArchimedean.1 inferInstance

end TauCeti.Examples.GlobalField
