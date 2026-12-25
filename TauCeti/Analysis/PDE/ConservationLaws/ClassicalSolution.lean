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

* `TauCeti.deriv_deriv_time_eq_of_conservationLaw`: where a classical solution is `C²`, it
  satisfies `∂ₜ²U = 2 f'(U) f''(U) (∂ₓU)² + f'(U)² ∂ₓ²U`. The hypotheses are local to the point.
-/

public section

open Filter Topology

namespace TauCeti

/-- If `U (t, x)` is `C²` at a point, solves `∂ₜU + f'(U) ∂ₓU = 0` near that point, and `f'` is
differentiable at the value of `U` there, then at that point `∂ₜ²U = ∂ₓ(f'(U)² ∂ₓU)`, written out
as `∂ₜ²U = 2 f'(U) f''(U) (∂ₓU)² + f'(U)² ∂ₓ²U`. -/
theorem deriv_deriv_time_eq_of_conservationLaw {f : ℝ → ℝ} {U : ℝ × ℝ → ℝ} {t x : ℝ}
    (hf : DifferentiableAt ℝ (deriv f) (U (t, x))) (hU : ContDiffAt ℝ 2 U (t, x))
    (hsol : ∀ᶠ z in 𝓝 (t, x),
      deriv (fun s ↦ U (s, z.2)) z.1 + deriv f (U z) * deriv (fun y ↦ U (z.1, y)) z.2 = 0) :
    deriv (deriv fun s ↦ U (s, x)) t =
      2 * deriv f (U (t, x)) * deriv (deriv f) (U (t, x)) * deriv (fun y ↦ U (t, y)) x ^ 2 +
        deriv f (U (t, x)) ^ 2 * deriv (deriv fun y ↦ U (t, y)) x := by
  have hU1 : ∀ᶠ z in 𝓝 (t, x), DifferentiableAt ℝ U z :=
    (hU.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by norm_num)
  have hDU : DifferentiableAt ℝ (fderiv ℝ U) (t, x) :=
    (hU.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  -- the partial derivatives in time and space as derivatives of `U`
  have ht := hasDerivAt_slice_left hU1.self_of_nhds
  have hx := hasDerivAt_slice_right hU1.self_of_nhds
  have htt (e : ℝ × ℝ) := hasDerivAt_fderiv_apply_fst hDU e
  have hxx (e : ℝ × ℝ) := hasDerivAt_fderiv_apply_snd hDU e
  -- the equation near `(t, x)`, with the time derivative solved for
  have hsol' : ∀ᶠ z in 𝓝 (t, x),
      fderiv ℝ U z (1, 0) = -(deriv f (U z) * fderiv ℝ U z (0, 1)) := by
    filter_upwards [hU1, hsol] with z hz hs
    rw [(hasDerivAt_slice_left hz).deriv, (hasDerivAt_slice_right hz).deriv] at hs
    exact eq_neg_of_add_eq_zero_left hs
  -- the coordinate lines through `(t, x)`
  have hlt : Tendsto (fun r ↦ (r, x)) (𝓝 t) (𝓝 (t, x)) :=
    (Continuous.prodMk_left x).tendsto t
  have hlx : Tendsto (fun y ↦ (t, y)) (𝓝 x) (𝓝 (t, x)) :=
    (Continuous.prodMk_right t).tendsto x
  -- differentiate the equation in time
  have hdt : HasDerivAt (fun r ↦ -(deriv f (U (r, x)) * fderiv ℝ U (r, x) (0, 1)))
      (-(deriv (deriv f) (U (t, x)) * fderiv ℝ U (t, x) (1, 0) * fderiv ℝ U (t, x) (0, 1) +
        deriv f (U (t, x)) * fderiv ℝ (fderiv ℝ U) (t, x) (1, 0) (0, 1))) t :=
    ((hf.hasDerivAt.comp_of_eq t ht rfl).mul (htt (0, 1))).neg
  -- the mixed partial derivative, computed by differentiating the equation in space
  have hmixed : fderiv ℝ (fderiv ℝ U) (t, x) (0, 1) (1, 0) =
      -(deriv (deriv f) (U (t, x)) * fderiv ℝ U (t, x) (0, 1) * fderiv ℝ U (t, x) (0, 1) +
        deriv f (U (t, x)) * fderiv ℝ (fderiv ℝ U) (t, x) (0, 1) (0, 1)) := by
    refine (hxx (1, 0)).unique (HasDerivAt.congr_of_eventuallyEq ?_ (hlx.eventually hsol'))
    exact ((hf.hasDerivAt.comp_of_eq x hx rfl).mul (hxx (0, 1))).neg
  have hw : deriv (fun s ↦ U (s, x)) =ᶠ[𝓝 t]
      fun r ↦ -(deriv f (U (r, x)) * fderiv ℝ U (r, x) (0, 1)) := by
    filter_upwards [hlt.eventually hU1, hlt.eventually hsol'] with r hr hs
    exact (hasDerivAt_slice_left hr).deriv.trans hs
  have hv : deriv (fun y ↦ U (t, y)) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ U (t, y) (0, 1) :=
    (hlx.eventually hU1).mono fun _ hy ↦ (hasDerivAt_slice_right hy).deriv
  -- the mixed partial derivatives agree
  rw [hw.deriv_eq, hdt.deriv, hv.deriv_eq, (hxx (0, 1)).deriv, hx.deriv,
    hU.isSymmSndFDerivAt (by simp) (1, 0) (0, 1), hmixed, hsol'.self_of_nhds]
  ring

end TauCeti
