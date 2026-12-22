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
factorial `[n]_(f u)!`. For `ℤ[v, v⁻¹] → K`, `v ↦ q`, it follows that the quantum factorial `[n]!`
in `v^d`, as an element of `ℤ[v, v⁻¹]`, maps to the one in `q^d` as soon as the latter is nonzero.

## Main results

* `RingHom.map_laurentEval_laurentQuantumFactorial`: the value of `[n]_v!` at `u` maps to
  `[n]_(f u)!`, when `f u - (f u)⁻¹ ≠ 0`.
* `TauCeti.algebraMap_laurentEval_laurentQuantumFactorial`: the image of `[n]!` in `v^d` under
  `ℤ[v, v⁻¹] → K` is `[n]!` in `q^d`, when the latter is nonzero.
-/

public section

open LaurentPolynomial

namespace TauCeti

/-- Let `u` be a unit of `A` and `f : A →+* K` a homomorphism to a field with `f u - (f u)⁻¹ ≠ 0`.
Then `f` sends the value of `[n]_v!` at `u` to the quantum factorial `[n]_(f u)!`. -/
theorem _root_.RingHom.map_laurentEval_laurentQuantumFactorial {A K : Type*} [Ring A]
    [h : Algebra ℤ A] [Field K] (f : A →+* K) {u : Aˣ} (hu : f u - (f u)⁻¹ ≠ 0) (n : ℕ) :
    f (laurentEval u (laurentQuantumFactorial n)) = quantumFactorial (f u) n := by
  -- All `ℤ`-algebra structures on `A` are equal, and `f.toIntAlgHom` is for the canonical one.
  obtain rfl : h = Ring.toIntAlgebra A := Subsingleton.elim _ _
  have h := DFunLike.congr_fun (comp_laurentEval f.toIntAlgHom u) (laurentQuantumFactorial n)
  rw [AlgHom.comp_apply, RingHom.toIntAlgHom_apply] at h
  rw [h, laurentEval_laurentQuantumFactorial (u := Units.map (f.toIntAlgHom : A →* K) u)
    (by simpa using hu)]
  simp

/-- Let `K` be a field with a `ℤ[v, v⁻¹]`-algebra structure `v ↦ q`. The quantum factorial `[n]!` in
`v^d`, as an element of `ℤ[v, v⁻¹]`, maps to the quantum factorial in `q^d`, if the latter is not
zero. -/
theorem algebraMap_laurentEval_laurentQuantumFactorial {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K]
    {d n : ℕ} (hn : quantumFactorial (laurentParameter K ^ d) n ≠ 0) :
    algebraMap ℤ[T;T⁻¹] K
        (laurentEval (genericUnit ℤ ^ d) (laurentQuantumFactorial n)) =
      quantumFactorial (laurentParameter K ^ d) n := by
  rcases eq_or_ne n 0 with rfl | hn₀
  · simp
  have hu : algebraMap ℤ[T;T⁻¹] K (genericUnit ℤ ^ d : ℤ[T;T⁻¹]ˣ) =
      laurentParameter K ^ d := by simp
  rw [RingHom.map_laurentEval_laurentQuantumFactorial _
    (by rw [hu]; exact sub_inv_ne_zero_of_quantumFactorial_ne_zero hn₀ hn), hu]

end TauCeti
