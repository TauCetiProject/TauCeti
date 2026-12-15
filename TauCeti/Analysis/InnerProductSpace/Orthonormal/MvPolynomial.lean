/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Polynomials in orthonormal coordinates

Let `u` be an orthonormal basis, indexed by a finite type `ι`, of a real inner product space `E`.
A polynomial `q : MvPolynomial ι ℝ` defines the function `x ↦ eval (fun i => ⟪u i, x⟫) q` on
`E`, its evaluation in the coordinates `⟪u i, x⟫` of `u`. Since these coordinates identify `E`
with `ℝ^ι`, evaluation is injective, and the linear form `∑ i, ⟪u i, a⟫ • X i` evaluates to
`x ↦ ⟪a, x⟫`.

## Main definitions

* `OrthonormalBasis.evalInner`: evaluation in the coordinates of `u`, as a linear map from
  polynomials to functions on `E`.

## Main results

* `OrthonormalBasis.eq_zero_of_forall_eval_inner_eq_zero`,
  `OrthonormalBasis.evalInner_injective`: a polynomial whose evaluation in the coordinates of `u`
  vanishes on `E` is zero.
* `OrthonormalBasis.eval_inner_sum_smul_X`: the linear form `∑ i, ⟪u i, a⟫ • X i` evaluates to
  `x ↦ ⟪a, x⟫`.
* `OrthonormalBasis.eval_inner_aeval_sum_smul_X`: for a univariate polynomial `r`, the ridge
  polynomial `r (∑ i, ⟪u i, a⟫ • X i)` evaluates to `x ↦ r ⟪a, x⟫`.
-/

public section

open MvPolynomial
open scoped RealInnerProductSpace Polynomial

namespace OrthonormalBasis

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A polynomial in the coordinates `⟪u i, x⟫` of an orthonormal basis that vanishes at every
point of `E` is zero. -/
theorem eq_zero_of_forall_eval_inner_eq_zero (u : OrthonormalBasis ι ℝ E)
    {q : MvPolynomial ι ℝ} (h : ∀ x : E, eval (fun i => ⟪u i, x⟫) q = 0) : q = 0 := by
  refine MvPolynomial.funext fun w ↦ ?_
  have hw : (fun i => ⟪u i, u.repr.symm (WithLp.toLp 2 w)⟫) = w := by
    ext i
    simp [← u.repr_apply_apply]
  simpa [hw] using h (u.repr.symm (WithLp.toLp 2 w))

/-- In the coordinates of an orthonormal basis `u`, the linear form `∑ i, ⟪u i, a⟫ • X i` is
`x ↦ ⟪a, x⟫`. -/
theorem eval_inner_sum_smul_X (u : OrthonormalBasis ι ℝ E) (a x : E) :
    eval (fun i => ⟪u i, x⟫) (∑ i, ⟪u i, a⟫ • X i : MvPolynomial ι ℝ) = ⟪a, x⟫ := by
  simp only [map_sum, smul_eval, eval_X]
  rw [← u.sum_inner_mul_inner a x]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]

/-- In the coordinates of an orthonormal basis `u`, the ridge polynomial
`r (∑ i, ⟪u i, a⟫ • X i)` is `x ↦ r ⟪a, x⟫`. -/
theorem eval_inner_aeval_sum_smul_X (u : OrthonormalBasis ι ℝ E) (a x : E) (r : ℝ[X]) :
    eval (fun i => ⟪u i, x⟫)
      (Polynomial.aeval (∑ i, ⟪u i, a⟫ • X i : MvPolynomial ι ℝ) r) = r.eval ⟪a, x⟫ := by
  rw [← coe_aeval_eq_eval, RingHom.coe_coe, ← Polynomial.aeval_algHom_apply, aeval_eq_eval,
    u.eval_inner_sum_smul_X, Polynomial.coe_aeval_eq_eval]

/-- Evaluation of polynomials in the coordinates `⟪u i, x⟫` of an orthonormal basis `u`, as a
linear map from polynomials to functions on `E`. -/
noncomputable def evalInner (u : OrthonormalBasis ι ℝ E) :
    MvPolynomial ι ℝ →ₗ[ℝ] E → ℝ where
  toFun q x := eval (fun i => ⟪u i, x⟫) q
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := funext fun _ ↦ by simp

/-- The value of `u.evalInner q` at `x` is the evaluation of `q` at the coordinates of `x`. -/
@[simp]
theorem evalInner_apply (u : OrthonormalBasis ι ℝ E) (q : MvPolynomial ι ℝ) (x : E) :
    u.evalInner q x = eval (fun i => ⟪u i, x⟫) q :=
  (rfl)

/-- Evaluation in the coordinates of an orthonormal basis is injective on polynomials. -/
theorem evalInner_injective (u : OrthonormalBasis ι ℝ E) : Function.Injective u.evalInner :=
  (injective_iff_map_eq_zero u.evalInner).mpr fun _ hq ↦
    u.eq_zero_of_forall_eval_inner_eq_zero fun x ↦ by rw [← u.evalInner_apply, hq, Pi.zero_apply]

end OrthonormalBasis
