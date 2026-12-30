/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# The conjugate Wirtinger derivative of a polynomial expression

For real-differentiable functions `f_i : V → ℂ` on a complex normed space and a polynomial `p` with
complex coefficients, the chain rule for the holomorphic function `p` reads

`\bar∂ (p(f)) = ∑ i, (∂p/∂X_i)(f) \bar∂ f_i`.

In particular `\bar∂ (p(f))` at a point depends only on the values of the `f_i` and of the
`\bar∂ f_i` there.

## Main results

* `TauCeti.conjWirtingerDeriv_eval_mvPolynomial`: the chain rule.
-/

public section

open MvPolynomial

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **The chain rule for the conjugate Wirtinger derivative of a polynomial expression**:
`\bar∂ (p(f)) = ∑ i, (∂p/∂X_i)(f) \bar∂ f_i` for real-differentiable functions `f_i`. -/
theorem conjWirtingerDeriv_eval_mvPolynomial {σ : Type*} [Fintype σ] {f : σ → V → ℂ} {x : V}
    (hf : ∀ i, DifferentiableAt ℝ (f i) x) (p : MvPolynomial σ ℂ) :
    conjWirtingerDeriv (fun y ↦ eval (fun i ↦ f i y) p) x =
      ∑ i, eval (fun i ↦ f i x) (pderiv i p) • conjWirtingerDeriv (f i) x := by
  refine conjWirtingerDeriv_eq_sum_smul (HasFDerivAt.fderiv ?_)
  refine (((p.hasFDerivAt_eval fun i ↦ f i x).restrictScalars ℝ).comp x
    (hasFDerivAt_pi.2 fun i ↦ (hf i).hasFDerivAt)).congr_fderiv ?_
  ext v
  simp [_root_.sum_apply]

end TauCeti
