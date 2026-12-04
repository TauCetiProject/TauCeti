/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Trace of a polynomial evaluated on a matrix homomorphism

For a monoid homomorphism `φ : G →* Matrix n n K` over a commutative semiring `K`, expanding
`Polynomial.aeval (φ s) P` as a finite sum of powers of `φ s` expresses
`(Polynomial.aeval (φ s) P * φ g).trace` as a linear combination of the traces
`(φ (s ^ l * g)).trace`
(`MonoidHom.trace_aeval_mul_eq_sum_range`).
-/

public section

open Polynomial

namespace MonoidHom

/-- For any monoid homomorphism `φ : G →* Matrix n n K`, `s g : G`, and polynomial `P : K[X]` of
degree `< N`, the trace `(Polynomial.aeval (φ s) P * φ g).trace` expands as
`∑ l ∈ Finset.range N, P.coeff l * (φ (s ^ l * g)).trace`. -/
theorem trace_aeval_mul_eq_sum_range {K G n : Type*} [CommSemiring K] [Monoid G] [Fintype n]
    [DecidableEq n] (φ : G →* Matrix n n K) (s g : G) {N : ℕ} {P : K[X]} (hP : P.natDegree < N) :
    (Polynomial.aeval (φ s) P * φ g).trace =
      ∑ l ∈ Finset.range N, P.coeff l * (φ (s ^ l * g)).trace := by
  rw [Polynomial.aeval_eq_sum_range' hP]
  simp [Finset.sum_mul, Matrix.trace_sum, Matrix.trace_smul, map_mul, map_pow]

end MonoidHom
