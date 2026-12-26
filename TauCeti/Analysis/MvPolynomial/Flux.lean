/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.MvPolynomial.PolynomialSpace
public import TauCeti.RingTheory.MvPolynomial.PolynomialVectorFields

/-!
# The flux of a polynomial for a constant coefficient

For a real matrix `D` and a polynomial `q`, the formal flux `polyFlux D q = D ∇q` evaluates on
`EuclideanSpace ℝ ι` to the matrix `D` applied to the analytic gradient of `q`.

## Main results

* `TauCeti.polynomialEvalₗ_polyFlux`: the evaluation of the formal flux.
-/

public section

open MvPolynomial
open scoped Gradient

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The flux `D ∇q` of a polynomial evaluates to the matrix `D` applied to its gradient. -/
theorem polynomialEvalₗ_polyFlux (D : Matrix ι ι ℝ) (q : MvPolynomial ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    (fun i ↦ polynomialEvalₗ ι (polyFlux D q i) x) =
      D.mulVec (∇ (polynomialEvalₗ ι q) x : EuclideanSpace ℝ ι) := by
  classical
  ext i
  rw [q.gradient_polynomialEvalₗ]
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]

end TauCeti
