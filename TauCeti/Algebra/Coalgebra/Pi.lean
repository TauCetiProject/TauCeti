/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.Basic

/-!
# Comultiplication and counit of a finite product of coalgebras

Mathlib's coalgebra structure on a finite product `Π i, A i` is defined on the elements
`Pi.single i a`. This file records its comultiplication and counit on an arbitrary element, as
sums over the index type: `Δ f = ∑ i, (single i ⊗ single i) (Δ (f i))` and
`ε f = ∑ i, ε (f i)`.
-/

public section

open Coalgebra TensorProduct

namespace Pi

variable {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
  {A : n → Type*} [Π i, AddCommMonoid (A i)] [Π i, Module R (A i)] [Π i, CoalgebraStruct R (A i)]

theorem comul_eq_sum (f : Π i, A i) :
    comul (R := R) f =
      ∑ i, map (LinearMap.single R A i) (LinearMap.single R A i) (comul (f i)) := by
  conv_lhs => rw [← Finset.univ_sum_single f]
  simp [map_sum]

theorem counit_eq_sum (f : Π i, A i) : counit (R := R) f = ∑ i, counit (R := R) (f i) := by
  conv_lhs => rw [← Finset.univ_sum_single f]
  simp [map_sum]

end Pi
