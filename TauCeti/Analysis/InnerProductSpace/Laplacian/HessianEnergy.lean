/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.GradientEnergy

/-!
# The `L²` norm of the Hessian is the `L²` norm of the Laplacian

For a compactly supported `C²` function `φ`, the derivative of the gradient field `u = ∇φ` is the
Hessian `D²φ`, which is self-adjoint. Its antisymmetric part vanishes, so the gradient-energy
identity `‖∇u‖²_{L²(μ)} = ½ ‖∇u - (∇u)†‖²_{L²(μ)} + ‖div u‖²_{L²(μ)}` of
`TauCeti.HasWeakFDerivOn.integral_sq_hilbertSchmidtNorm_eq_sub_adjoint_div_two_add_trace_sq`,
which holds for an additive Haar measure `μ`, puts all of the energy into the divergence
`div u = Δφ = tr D²φ`. The Hessian energy uses the pointwise Hilbert–Schmidt norm `‖D²φ‖_HS`.

## Main statements

* `ContDiff.integral_sq_hilbertSchmidtNorm_hessianOperator_eq_integral_laplacian_sq`:
  for an additive Haar measure `μ`, the classical `L²` identity `∫ ‖D²φ‖_HS² dμ = ∫ (Δφ)² dμ`.
-/

public section

open MeasureTheory ContinuousLinearMap Laplacian TauCeti
open scoped Gradient

namespace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {φ : E → ℝ}

/-- **The `L²` norm of the Hessian is the `L²` norm of the Laplacian.** For a compactly supported
`C²` function `φ` and an additive Haar measure `μ`, `∫ ‖D²φ‖_HS² dμ = ∫ (Δφ)² dμ`, with the
pointwise Hilbert–Schmidt norm of the Hessian. -/
theorem integral_sq_hilbertSchmidtNorm_hessianOperator_eq_integral_laplacian_sq
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ∫ x, (hessianOperator φ x).hilbertSchmidtNorm ^ 2 ∂μ = ∫ x, Δ φ x ^ 2 ∂μ := by
  have hgrad : ContDiff ℝ 1 (∇ φ) := hφ.gradient_right (by norm_num)
  have hweak : HasWeakFDerivOn μ ⊤ (∇ φ) (hessianOperator φ) := by
    simpa only [← funext (fderiv_gradient φ)] using hgrad.contDiffOn.hasWeakFDerivOn_fderiv
  have hH : HasCompactSupport (hessianOperator φ) := by
    simpa only [← funext (fderiv_gradient φ)] using hc.gradient.fderiv (𝕜 := ℝ)
  rw [hweak.integral_sq_hilbertSchmidtNorm_eq_sub_adjoint_div_two_add_trace_sq
    (hc.memLp_gradient (hφ.of_le (by norm_num)))
    ((hφ.contDiff_hessianOperator (m := 0) (by norm_num)).continuous.memLp_of_hasCompactSupport
      hH)]
  -- The Laplacian is the trace of the Hessian operator, the derivative of the gradient.
  have hΔ (x : E) : Δ φ x = LinearMap.trace ℝ E (hessianOperator φ x).toLinearMap := by
    rw [laplacian_eq_trace_iteratedGradientChain_one, ← fderiv_gradient,
      ← iteratedGradientChain_zero, ← iteratedGradientChain_succ]
  simp [fun x ↦ (hφ.contDiffAt (x := x)).isSelfAdjoint_hessianOperator.adjoint_eq, hΔ]

end ContDiff
