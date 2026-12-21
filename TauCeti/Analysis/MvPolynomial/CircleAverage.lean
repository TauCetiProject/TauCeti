/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.Complex.MeanValue

/-!
# Circle averages of rescaled polynomials

Give each variable `X x` of a complex polynomial `P` a degree `w x`, and let `P_s` be `P` with every
`X x` replaced by `s ^ w x • X x`. The average of `P_s` over a circle around `0` is `P_0`, which
keeps the variables of degree `0` and sets all others to `0`. This is stated for the image of `P_s`
under any linear map to a complex Banach space.

## Main results

* `MvPolynomial.circleAverage_map_aeval_pow_smul_X`: the average over the circle of radius `r`
  around `0` of `L P_s` is `L P_0`.

## Attribution

Adapted from `New.Rows.differentiable_apply_bind₁_pow_smul` and the averaging step of
`New.Rows.circleAverage_frameTorus_polyVector` in
`src/New/Determinant/Exchange/ExplicitMatching.lean` of
<https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0),
which descends from <https://github.com/lsernau/grh-lean>.
-/

public section

namespace MvPolynomial

/-- For a linear map `L` from complex polynomials to a complex Banach space and degrees `w x`, the
average over the circle of radius `r` around `0` of `L P_s`, where `P_s` is `P` with each `X x`
replaced by `s ^ w x • X x`, is `L P_0`. -/
theorem circleAverage_map_aeval_pow_smul_X {σ V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] (L : MvPolynomial σ ℂ →ₗ[ℂ] V) (w : σ → ℕ) (P : MvPolynomial σ ℂ) (r : ℝ) :
    Real.circleAverage (fun s ↦ L (aeval (fun x ↦ s ^ w x • X (R := ℂ) x) P)) 0 r =
      L (aeval (fun x ↦ (0 : ℂ) ^ w x • X (R := ℂ) x) P) := by
  have h_diff : Differentiable ℂ fun s : ℂ ↦ L (aeval (fun x ↦ s ^ w x • X (R := ℂ) x) P) := by
    simp only [aeval_def, eval₂_eq, algebraMap_eq, C_mul', smul_pow, Finset.prod_smul, map_sum,
      map_smul]
    fun_prop
  exact h_diff.diffContOnCl.circleAverage

end MvPolynomial
