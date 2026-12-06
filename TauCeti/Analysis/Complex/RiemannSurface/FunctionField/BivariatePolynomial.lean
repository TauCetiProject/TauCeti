/-
Copyright (c) 2026 The Tau Ceti contributors, Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField
public import Mathlib.Algebra.Polynomial.Bivariate

/-!
# Evaluation of a bivariate polynomial in meromorphic functions

At a point where two meromorphic functions on a connected Riemann surface take finite values,
evaluation commutes with substitution into a complex bivariate polynomial.

## Provenance

Xiangmiao Yin's [`evalJLevelHol_apply`](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/ModularFunctionField.lean#L55-L62)
evaluates a polynomial at the pair of holomorphic functions `j` and `levelJ`.
Here polynomial induction gives the finite-value formula for any pair of meromorphic functions.
-/

public noncomputable section

open Polynomial
open scoped Manifold Polynomial.Bivariate

namespace TauCeti.RiemannSurface.MeromorphicFunction

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
  [ConnectedSpace S]

/-- If both meromorphic functions take finite values at a point, evaluating a bivariate
polynomial at those functions gives the polynomial in the two values there. -/
theorem aevalAeval_apply_of_eq_coe {f g : MeromorphicFunction S} {t : S}
    {x y : ℂ} (hf : f t = x) (hg : g t = y) (p : ℂ[X][Y]) :
    aevalAeval f g p t = (aevalAeval x y p : ℂ) := by
  induction p using Polynomial.induction_on with
  | C a => simpa only [aevalAeval_C, coe_aeval_eq_eval] using aeval_apply_of_eq_coe hf a
  | add p q hp hq => simpa only [map_add] using add_apply_of_eq_coe hp hq
  | monomial k a h =>
    rw [pow_succ, ← mul_assoc, map_mul, aevalAeval_Y, mul_apply_of_eq_coe h hg]
    simp [mul_assoc]

end TauCeti.RiemannSurface.MeromorphicFunction
