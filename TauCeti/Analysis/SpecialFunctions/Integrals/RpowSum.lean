/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrating differences of real powers

`TauCeti.mul_integral_rpow_sub_sum` expresses the error in approximating a power by a finite
linear combination of powers as an integral of the corresponding derivative error.
This is the integration step in the Müntz–Szász theorem (P. Borwein and T. Erdélyi,
*Polynomials and Polynomial Inequalities*, §4.2, p. 173), adapted from B. Braams,
`lean-CKMA`, `CKMA/Analysis/Approximation/Polynomial/Muntz.lean`, `integral_muntzResidual`.
-/

public section

open MeasureTheory

namespace TauCeti

variable {ι : Type*} {lam : ι → ℝ}

/-- The antiderivative identity behind the derivative trick: for positive exponents, `q` times the
integral over `[0, x]` of `t ^ (q - 1) - ∑ cₖ t ^ (λₖ - 1)` is `x ^ q - ∑ (q cₖ / λₖ) x ^ λₖ`. -/
theorem mul_integral_rpow_sub_sum {q : ℝ} (hq : 0 < q) (hlam : ∀ k, 0 < lam k)
    (s : Finset ι) (c : ι → ℝ) (x : ℝ) :
    q * ∫ t in (0 : ℝ)..x, (t ^ (q - 1) - ∑ k ∈ s, c k * t ^ (lam k - 1)) =
      x ^ q - ∑ k ∈ s, q * c k / lam k * x ^ lam k := by
  have hint {r : ℝ} (hr : 0 < r) : IntervalIntegrable (fun t : ℝ ↦ t ^ (r - 1)) volume 0 x :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hval {r : ℝ} (hr : 0 < r) : ∫ t in (0 : ℝ)..x, t ^ (r - 1) = x ^ r / r := by
    rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hr.ne', sub_zero]
  have hterm (k : ι) : IntervalIntegrable (fun t : ℝ ↦ c k * t ^ (lam k - 1)) volume 0 x :=
    (hint (hlam k)).const_mul (c k)
  have hsum : IntervalIntegrable (fun t : ℝ ↦ ∑ k ∈ s, c k * t ^ (lam k - 1)) volume 0 x := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum s fun k _ ↦ hterm k
  rw [intervalIntegral.integral_sub (hint hq) hsum,
    intervalIntegral.integral_finsetSum fun k _ ↦ hterm k, hval hq,
    mul_sub, mul_div_cancel₀ _ hq.ne', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, hval (hlam k)]
  field_simp [(hlam k).ne']

end TauCeti
