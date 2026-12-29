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
import Mathlib.Algebra.Order.Chebyshev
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
* `TauCeti.inner_toEuclideanCLM_gradient_mem_polynomialsDegLE`: the components of the flux `B ∇q`
  are polynomials of degree at most `deg q - 1`.
* `TauCeti.sq_polynomialEvalₗ_polyDivergence_le`: the square of the divergence is bounded by the
  squared derivatives of the components.
* `TauCeti.polynomialEvalₗ_polyDivergence_mem_polynomialsDegLE`: the divergence of a field of
  degree at most `k` has degree at most `k - 1`.
-/

public section

namespace TauCeti

open MvPolynomial
open scoped Gradient Matrix RealInnerProductSpace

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

/-- A component `⟪B ∇r, e⟫` of the flux of a polynomial `r` of degree at most `k` under a constant
matrix `B` is a polynomial of degree at most `k - 1`. -/
theorem inner_toEuclideanCLM_gradient_mem_polynomialsDegLE [DecidableEq ι] {k : ℕ}
    {r : MvPolynomial ι ℝ} (hr : r.totalDegree ≤ k) (B : Matrix ι ι ℝ) (e : EuclideanSpace ℝ ι) :
    (fun x ↦ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) B (∇ (polynomialEvalₗ ι r) x), e⟫) ∈
      polynomialsDegLE ι (k - 1) := by
  have hmem := fderiv_apply_mem_polynomialsDegLE
    ((polynomialEvalₗ_mem_polynomialsDegLE_iff ι k r).2 hr)
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) B).adjoint e)
  convert hmem using 2 with x
  rw [← ContinuousLinearMap.adjoint_inner_right, inner_gradient_left]

/-- The square of the divergence of a polynomial field is at most the number of coordinates times
the sum of the squared norms of the derivatives of the components. -/
theorem sq_polynomialEvalₗ_polyDivergence_le (v : ι → MvPolynomial ι ℝ) (x : EuclideanSpace ℝ ι) :
    polynomialEvalₗ ι (polyDivergence v) x ^ 2 ≤
      Fintype.card ι * ∑ l, ‖fderiv ℝ (polynomialEvalₗ ι (v l)) x‖ ^ 2 := by
  classical
  rw [polyDivergence_apply, map_sum, Finset.sum_apply]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  rw [Finset.card_univ]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_) (Nat.cast_nonneg _)
  rw [← MvPolynomial.fderiv_polynomialEvalₗ_single, sq_le_sq, abs_norm, ← Real.norm_eq_abs]
  refine ((fderiv ℝ (polynomialEvalₗ ι (v l)) x).le_opNorm
    (EuclideanSpace.single l 1)).trans_eq ?_
  simp

/-- The divergence of a polynomial field of total degree at most `k` evaluates to a polynomial
function of degree at most `k - 1`. -/
theorem polynomialEvalₗ_polyDivergence_mem_polynomialsDegLE {k : ℕ} {v : ι → MvPolynomial ι ℝ}
    (hv : v ∈ polyFieldsTotalDegreeLE ι ℝ k) :
    polynomialEvalₗ ι (polyDivergence v) ∈ polynomialsDegLE ι (k - 1) := by
  rw [polynomialEvalₗ_mem_polynomialsDegLE_iff, ← mem_restrictTotalDegree]
  exact map_polyDivergence_polyFieldsTotalDegreeLE _
    ⟨v, polyFieldsTotalDegreeLE_mono (by omega) hv, rfl⟩

end TauCeti
