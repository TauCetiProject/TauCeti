/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Factorial

/-!
# Quantum factorials at a unit of a ring, mapped to a field

The Laurent quantum factorial `[n]_v!` can be evaluated at a unit `u` of any ring `A`, where its
value is a substitute for `[n]_u!` that needs no division by `u - u⁻¹`. This file records that a
ring homomorphism `f` from `A` to a field with `f u ≠ (f u)⁻¹` sends this value to the quantum
factorial `[n]_(f u)!`.

## Main results

* `TauCeti.map_laurentEval_laurentQuantumFactorial`: the value of `[n]_v!` at `u` maps to
  `[n]_(f u)!`, when `f u - (f u)⁻¹ ≠ 0`.
-/

public section

namespace TauCeti

/-- Let `u` be a unit of `A` and `f : A →+* K` a homomorphism to a field with `f u - (f u)⁻¹ ≠ 0`.
Then `f` sends the value of `[n]_v!` at `u` to the quantum factorial `[n]_(f u)!`. -/
theorem map_laurentEval_laurentQuantumFactorial {A K : Type*} [Ring A] [h : Algebra ℤ A] [Field K]
    (f : A →+* K) {u : Aˣ} (hu : f u - (f u)⁻¹ ≠ 0) (n : ℕ) :
    f (laurentEval u (laurentQuantumFactorial n)) = quantumFactorial (f u) n := by
  obtain rfl : h = Ring.toIntAlgebra A := Subsingleton.elim _ _
  exact (DFunLike.congr_fun (laurentEval_unique (Units.map (f : A →* K) u)
    (f.toIntAlgHom.comp (laurentEval u)) (by simp)) _).trans
    (laurentEval_laurentQuantumFactorial (u := Units.map (f : A →* K) u) hu n)

end TauCeti
