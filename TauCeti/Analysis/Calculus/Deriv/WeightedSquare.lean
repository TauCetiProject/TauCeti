/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Weighted derivatives of a square

The second derivative of a square under the operator `f ↦ f' / v` satisfies the usual square
rule. A constant shift does not contribute.

Formalization references: https://github.com/frenzymath/lean-eval-submissions and
https://github.com/frenzymath/PoincareConjecture.
-/

open scoped ContDiff Topology

public section

namespace TauCeti

/-- The second derivative of `f² - c` under `f ↦ f' / v`, at a point where `v` is nonzero. -/
theorem deriv_div_deriv_div_sq_sub_const {f v : ℝ → ℝ} {x c : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hv : ContDiffAt ℝ 1 v x) (hv₀ : v x ≠ 0) :
    deriv (fun y ↦ deriv (fun z ↦ f z ^ 2 - c) y / v y) x / v x =
      2 * (deriv f x / v x) ^ 2 + 2 * f x * (deriv (fun y ↦ deriv f y / v y) x / v x) := by
  let D : ℝ → ℝ := fun y ↦ deriv f y / v y
  have hf' : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hD : DifferentiableAt ℝ D x :=
    ((hf.derivWithin (m := 1) (by norm_num)).div hv hv₀).differentiableAt one_ne_zero
  have hfirst : (fun y ↦ deriv (fun z ↦ f z ^ 2 - c) y / v y) =ᶠ[𝓝 x]
      fun y ↦ 2 * f y * D y := by
    filter_upwards [hf.eventually (by norm_num)] with y hy
    simpa only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_div_assoc, D] using
      congrArg (· / v y) (((hy.differentiableAt (by norm_num)).hasDerivAt.pow 2).sub_const c).deriv
  have hprod : deriv (fun y ↦ 2 * f y * D y) x =
      2 * deriv f x * D x + 2 * f x * deriv D x :=
    ((hf'.hasDerivAt.const_mul 2).mul hD.hasDerivAt).deriv
  rw [hfirst.deriv_eq, hprod]
  -- Expand the first arclength derivative but keep its ordinary derivative as one term.
  change (2 * deriv f x * (deriv f x / v x) +
    2 * f x * deriv D x) / v x = _
  ring

end TauCeti
