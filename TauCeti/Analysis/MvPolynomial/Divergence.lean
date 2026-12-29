/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.PolynomialSpace
public import TauCeti.RingTheory.MvPolynomial.PolynomialVectorFields
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.Distribution.TestFunction.Divergence

/-!
# The divergence of a polynomial vector field

A real polynomial field `v : ι → MvPolynomial ι ℝ` evaluates to a vector field
`x ↦ (v₁(x), …, vₙ(x))` on `EuclideanSpace ℝ ι`. Its analytic divergence `tr (Dv)` is the
evaluation of the formal divergence `polyDivergence v = ∑ₗ ∂ₗ vₗ`.

## Main results

* `TauCeti.trace_fderiv_toLp_polynomialEvalₗ`: the trace of the derivative of the evaluated
  field is the evaluation of `polyDivergence v`.
* `MvPolynomial.toEuclideanCLM_gradient_polynomialEvalₗ`: the flux `B ∇q` of a polynomial `q`
  under a constant matrix `B` is the evaluation of the polynomial field
  `(B.map C) *ᵥ polyGradient q`.
* `TauCeti.polynomialEvalₗ_polyDivergence_mem_polynomialsDegLE`: the divergence of a field of
  degree at most `k` has degree at most `k - 1`.
-/

public section

namespace TauCeti

open MvPolynomial
open scoped Gradient Matrix

variable {ι : Type*} [Fintype ι]

/-- Evaluated as a vector field on `EuclideanSpace ℝ ι`, a real polynomial field has divergence
`tr (Dv)` equal to the evaluation of its formal divergence. -/
theorem trace_fderiv_toLp_polynomialEvalₗ (v : ι → MvPolynomial ι ℝ) (x : EuclideanSpace ℝ ι) :
    LinearMap.trace ℝ (EuclideanSpace ℝ ι)
        (fderiv ℝ (fun y ↦ WithLp.toLp 2 fun l ↦ polynomialEvalₗ ι (v l) y) x :
          EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) =
      polynomialEvalₗ ι (polyDivergence v) x := by
  classical
  rw [trace_fderiv_eq_sum_fderiv_apply_single
    ((contDiff_piLp' 2 fun l ↦ (v l).contDiff_polynomialEvalₗ (n := 1)).differentiable
      one_ne_zero x), polyDivergence_apply, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ ↦ MvPolynomial.fderiv_polynomialEvalₗ_single _ _ _

/-- The flux `B ∇q` of a real polynomial `q` under a constant matrix `B` is the evaluation of the
polynomial field `(B.map C) *ᵥ polyGradient q`. -/
theorem _root_.MvPolynomial.toEuclideanCLM_gradient_polynomialEvalₗ [DecidableEq ι]
    (q : MvPolynomial ι ℝ) (B : Matrix ι ι ℝ) :
    (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) B (∇ (polynomialEvalₗ ι q) y)) =
      fun y ↦ WithLp.toLp 2 fun l ↦ polynomialEvalₗ ι ((B.map C *ᵥ polyGradient q) l) y := by
  ext y l
  simp only [q.gradient_polynomialEvalₗ, Matrix.mulVec, dotProduct]
  simp [mul_comm]

/-- The divergence of a polynomial field of total degree at most `k` evaluates to a polynomial
function of degree at most `k - 1`. -/
theorem polynomialEvalₗ_polyDivergence_mem_polynomialsDegLE {k : ℕ} {v : ι → MvPolynomial ι ℝ}
    (hv : v ∈ polyFieldsTotalDegreeLE ι ℝ k) :
    polynomialEvalₗ ι (polyDivergence v) ∈ polynomialsDegLE ι (k - 1) := by
  rw [polynomialEvalₗ_mem_polynomialsDegLE_iff, ← mem_restrictTotalDegree]
  exact map_polyDivergence_polyFieldsTotalDegreeLE _
    ⟨v, polyFieldsTotalDegreeLE_mono (by omega) hv, rfl⟩

end TauCeti
