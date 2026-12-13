/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.TuringMachine.Computable

/-!
# Polynomial-time bit-string functions

Polynomial time means that a finite stack Turing machine computes the function with its
running time bounded by a polynomial in the binary input length.
-/

public section

namespace TauCeti.Computability

/-- A bit-string function is polynomial-time computable if a TM2 machine computes it in a
polynomial number of steps in its input length. -/
def IsPolyTime (f : List Bool → List Bool) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) id f)

/-- The machine witness for polynomial-time computability of a bit-string function. -/
theorem isPolyTime_iff {f : List Bool → List Bool} :
    IsPolyTime f ↔ Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) id f) := by
  rfl

/-- The identity function is computable in polynomial time. -/
theorem IsPolyTime.id : IsPolyTime (id : List Bool → List Bool) :=
  ⟨Turing.idComputableInPolyTime _root_.id⟩

end TauCeti.Computability
