/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Second time derivatives of classical solutions of scalar conservation laws

A classical solution `U (t, x)` of the scalar conservation law `∂ₜU + ∂ₓf(U) = 0`, written in the
quasilinear form `∂ₜU + f'(U) ∂ₓU = 0`, has its time derivatives determined by its space
derivatives: differentiating the equation in time and in space and using the symmetry of the mixed
partial derivatives gives `∂ₜ²U = ∂ₓ(f'(U)² ∂ₓU)`. This identity is what turns the time
derivatives in a Taylor expansion of the exact solution into space derivatives, as in the
modified-equation analysis of numerical schemes.

## Main results

* `TauCeti.deriv_deriv_time_eq_of_conservationLaw`: a `C²` classical solution satisfies
  `∂ₜ²U = 2 f'(U) f''(U) (∂ₓU)² + f'(U)² ∂ₓ²U`.
-/

public section

namespace TauCeti

/-- A classical solution `U (t, x)` of `∂ₜU + f'(U) ∂ₓU = 0` satisfies `∂ₜ²U = ∂ₓ(f'(U)² ∂ₓU)`,
written out as `∂ₜ²U = 2 f'(U) f''(U) (∂ₓU)² + f'(U)² ∂ₓ²U`. -/
theorem deriv_deriv_time_eq_of_conservationLaw {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {U : ℝ × ℝ → ℝ} (hU : ContDiff ℝ 2 U)
    (hsol : ∀ t x, deriv (fun s ↦ U (s, x)) t + deriv f (U (t, x)) * deriv (fun y ↦ U (t, y)) x = 0)
    (t x : ℝ) :
    deriv (deriv fun s ↦ U (s, x)) t =
      2 * deriv f (U (t, x)) * deriv (deriv f) (U (t, x)) * deriv (fun y ↦ U (t, y)) x ^ 2 +
        deriv f (U (t, x)) ^ 2 * deriv (deriv fun y ↦ U (t, y)) x := by
  have hU1 : Differentiable ℝ U := hU.differentiable (by norm_num)
  have hDU : Differentiable ℝ (fderiv ℝ U) :=
    (hU.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hf' (v : ℝ) : HasDerivAt (deriv f) (deriv (deriv f) v) v :=
    (hf.differentiable_deriv_two v).hasDerivAt
  -- the partial derivatives in time and space as derivatives of `U`
  have ht (s y : ℝ) := hasDerivAt_slice_left (hU1 (s, y))
  have hx (s y : ℝ) := hasDerivAt_slice_right (hU1 (s, y))
  have htt (e : ℝ × ℝ) := hasDerivAt_fderiv_apply_fst (hDU (t, x)) e
  have hxx (e : ℝ × ℝ) := hasDerivAt_fderiv_apply_snd (hDU (t, x)) e
  -- the equation, with the time derivative solved for
  have hsol' (s y : ℝ) :
      fderiv ℝ U (s, y) (1, 0) = -(deriv f (U (s, y)) * fderiv ℝ U (s, y) (0, 1)) := by
    rw [← (ht s y).deriv, ← (hx s y).deriv]
    linarith [hsol s y]
  -- differentiate the equation in time
  have hdt : HasDerivAt (fun r ↦ -(deriv f (U (r, x)) * fderiv ℝ U (r, x) (0, 1)))
      (-(deriv (deriv f) (U (t, x)) * fderiv ℝ U (t, x) (1, 0) * fderiv ℝ U (t, x) (0, 1) +
        deriv f (U (t, x)) * fderiv ℝ (fderiv ℝ U) (t, x) (1, 0) (0, 1))) t :=
    (((hf' _).comp t (ht t x)).mul (htt (0, 1))).neg
  -- the mixed partial derivative, computed by differentiating the equation in space
  have hmixed : fderiv ℝ (fderiv ℝ U) (t, x) (0, 1) (1, 0) =
      -(deriv (deriv f) (U (t, x)) * fderiv ℝ U (t, x) (0, 1) * fderiv ℝ U (t, x) (0, 1) +
        deriv f (U (t, x)) * fderiv ℝ (fderiv ℝ U) (t, x) (0, 1) (0, 1)) := by
    refine (hxx (1, 0)).unique ?_
    rw [show (fun y ↦ fderiv ℝ U (t, y) (1, 0)) = _ from funext fun y ↦ hsol' t y]
    exact (((hf' _).comp x (hx t x)).mul (hxx (0, 1))).neg
  have hw : deriv (fun s ↦ U (s, x)) = fun r ↦ -(deriv f (U (r, x)) * fderiv ℝ U (r, x) (0, 1)) :=
    funext fun r ↦ (ht r x).deriv.trans (hsol' r x)
  have hv : deriv (fun y ↦ U (t, y)) = fun y ↦ fderiv ℝ U (t, y) (0, 1) :=
    funext fun y ↦ (hx t y).deriv
  -- the mixed partial derivatives agree
  rw [hw, hdt.deriv, hv, (hxx (0, 1)).deriv,
    hU.contDiffAt.isSymmSndFDerivAt (by simp) (1, 0) (0, 1), hmixed, hsol']
  ring

end TauCeti
