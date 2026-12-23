/-
Copyright (c) 2026 Mischa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mischa
-/
module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Analysis.Complex.Basic

/-! # Borel measurable structure on complex matrices

Three-instance Mathlib compatibility shim equipping finite-dimensional complex matrices with
Borel MeasurableSpace, BorelSpace, and SecondCountableTopology typeclass instances.

## Implementation Notes

Paper proofs identify Matrix m n Complex with finite complex products, whereas Lean defines
Matrix without forwarding.
-/

@[expose] public section

namespace PhysProof

noncomputable instance matrixMeasurableSpace {m n : Type*} [Fintype m]
    [Fintype n] : MeasurableSpace (Matrix m n ℂ) := borel _

instance matrixBorelSpace {m n : Type*} [Fintype m] [Fintype n] :
    BorelSpace (Matrix m n ℂ) := ⟨rfl⟩

instance matrixSecondCountable {m n : Type*} [Finite m] [Finite n] :
    SecondCountableTopology (Matrix m n ℂ) :=
  inferInstanceAs (SecondCountableTopology (m → n → ℂ))

end PhysProof

end
