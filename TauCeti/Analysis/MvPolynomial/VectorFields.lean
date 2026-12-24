/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Analysis.MvPolynomial.PolynomialSpace
public import TauCeti.RingTheory.MvPolynomial.PolynomialVectorFields
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Distribution.TestFunction.Divergence

/-!
# Polynomial vector fields as functions

The formal operations on polynomial vector fields agree with the analytic ones on
`EuclideanSpace ℝ ι`:

* `TauCeti.trace_fderiv_toLp_polynomialEvalₗ`: the formal divergence `TauCeti.polyDivergence` is
  the trace of the derivative;
* `TauCeti.polynomialEvalₗ_polyFlux`: the formal flux `TauCeti.polyFlux D q` is the matrix `D`
  applied to the gradient of `q`.
-/

public section

open MvPolynomial
open scoped Gradient

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The trace of the derivative of a polynomial vector field is its formal divergence. -/
theorem trace_fderiv_toLp_polynomialEvalₗ (p : ι → MvPolynomial ι ℝ) (x : EuclideanSpace ℝ ι) :
    LinearMap.trace ℝ (EuclideanSpace ℝ ι)
        (fderiv ℝ (fun y ↦ WithLp.toLp 2 fun i ↦ polynomialEvalₗ ι (p i) y) x :
          EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) =
      polynomialEvalₗ ι (polyDivergence p) x := by
  classical
  have hd : DifferentiableAt ℝ (fun y ↦ WithLp.toLp 2 fun i ↦ polynomialEvalₗ ι (p i) y) x :=
    (contDiff_euclidean.2 fun i ↦ (p i).contDiff_polynomialEvalₗ (n := 1)).differentiable
      one_ne_zero x
  rw [trace_fderiv_eq_sum_fderiv_apply_single hd, polyDivergence_apply, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ (p i).fderiv_polynomialEvalₗ_single x i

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
