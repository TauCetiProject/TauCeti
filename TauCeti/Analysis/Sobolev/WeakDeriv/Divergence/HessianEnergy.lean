/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.GradientEnergy
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompactSupport

/-!
# The `L²` norm of the Hessian is the `L²` norm of the Laplacian

For a compactly supported `C²` function `φ`, the derivative of the gradient field `u = ∇φ` is the
Hessian `D²φ`, which is self-adjoint. Its antisymmetric part vanishes, so the gradient-energy
identity `‖∇u‖²_{L²(μ)} = ½ ‖∇u - (∇u)†‖²_{L²(μ)} + ‖div u‖²_{L²(μ)}` of
`TauCeti.HasWeakFDerivOn.integral_sq_hilbertSchmidtNorm_eq_sub_adjoint_div_two_add_trace_sq`,
which holds for an additive Haar measure `μ`, puts all of the energy into the divergence
`div u = Δφ = tr D²φ`. The Hessian energy uses the pointwise Hilbert–Schmidt norm `‖D²φ‖_HS`.

## Main statements

* `TauCeti.integral_sq_hilbertSchmidtNorm_hessianOperator_eq_integral_laplacian_sq`:
  for an additive Haar measure `μ`, the classical `L²` identity `∫ ‖D²φ‖_HS² dμ = ∫ (Δφ)² dμ`.
* `TauCeti.integral_sq_hilbertSchmidtNorm_hessianOperator_pos`: on a space of positive
  dimension, a nonzero such `φ` has `0 < ∫ ‖D²φ‖_HS² dμ` for every measure `μ` that is positive
  on open sets and finite on compact sets.
-/

public section

open MeasureTheory ContinuousLinearMap Laplacian
open scoped Gradient

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {μ : Measure E} {φ : E → ℝ}

/-- **The `L²` norm of the Hessian is the `L²` norm of the Laplacian.** For a compactly supported
`C²` function `φ` and an additive Haar measure `μ`, `∫ ‖D²φ‖_HS² dμ = ∫ (Δφ)² dμ`, with the
pointwise Hilbert–Schmidt norm of the Hessian. -/
theorem integral_sq_hilbertSchmidtNorm_hessianOperator_eq_integral_laplacian_sq [BorelSpace E]
    [μ.IsAddHaarMeasure] (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ∫ x, (hessianOperator φ x).hilbertSchmidtNorm ^ 2 ∂μ = ∫ x, Δ φ x ^ 2 ∂μ := by
  have hgrad : ContDiff ℝ 1 (∇ φ) := hφ.gradient_right (by norm_num)
  have hweak : HasWeakFDerivOn μ ⊤ (∇ φ) (hessianOperator φ) := by
    simpa only [← funext (fderiv_gradient φ)] using hgrad.contDiffOn.hasWeakFDerivOn_fderiv
  have hH : HasCompactSupport (hessianOperator φ) := by
    simpa only [iteratedGradientChain_succ, iteratedGradientChain_zero,
      ← funext (fderiv_gradient φ)] using hasCompactSupport_iteratedGradientChain hc 1
  rw [hweak.integral_sq_hilbertSchmidtNorm_eq_sub_adjoint_div_two_add_trace_sq
    (hc.memLp_gradient (hφ.of_le (by norm_num)))
    ((hφ.contDiff_hessianOperator (m := 0) (by norm_num)).continuous.memLp_of_hasCompactSupport
      hH)]
  -- The Laplacian is the trace of the Hessian operator, the derivative of the gradient.
  have hΔ (x : E) : Δ φ x = LinearMap.trace ℝ E (hessianOperator φ x).toLinearMap := by
    rw [laplacian_eq_trace_iteratedGradientChain_one, ← fderiv_gradient,
      ← iteratedGradientChain_zero, ← iteratedGradientChain_succ]
  simp only [fun x ↦ (hφ.contDiffAt (x := x)).isSelfAdjoint_hessianOperator.adjoint_eq, sub_self,
    hilbertSchmidtNorm_zero, integral_zero, zero_div, zero_add, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, hΔ]

/-- **The Hessian energy of a nonzero test function is positive.** On a space of positive
dimension, a nonzero compactly supported `C²` function `φ` has `0 < ∫ ‖D²φ‖_HS² dμ`, with the
pointwise Hilbert–Schmidt norm, for every measure `μ` that is positive on open sets and finite on
compact sets. -/
theorem integral_sq_hilbertSchmidtNorm_hessianOperator_pos [Nontrivial E] [OpensMeasurableSpace E]
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) (hne : φ ≠ 0) :
    0 < ∫ x, (hessianOperator φ x).hilbertSchmidtNorm ^ 2 ∂μ := by
  -- Some second derivative of `φ`, hence some Hessian, is nonzero.
  obtain ⟨x, hx⟩ := hc.exists_iteratedFDeriv_ne_zero (n := 2) hφ hne
  have hH : HasCompactSupport (hessianOperator φ) := by
    simpa only [iteratedGradientChain_succ, iteratedGradientChain_zero,
      ← funext (fderiv_gradient φ)] using hasCompactSupport_iteratedGradientChain hc 1
  have hHx : (hessianOperator φ x).hilbertSchmidtNorm ^ 2 ≠ 0 := by
    rw [← hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm, Ne,
      hilbertSchmidtInner_self_eq_zero_iff]
    refine fun h ↦ hx (ContinuousMultilinearMap.ext fun m ↦ ?_)
    rw [iteratedFDeriv_two_apply, ← inner_hessianOperator_left, h, zero_apply, inner_zero_left,
      _root_.zero_apply]
  have hcont : Continuous fun y ↦ (hessianOperator φ y).hilbertSchmidtNorm ^ 2 := by
    have hH := (hφ.contDiff_hessianOperator (m := 0) (by norm_num)).continuous
    simp only [sq_hilbertSchmidtNorm_eq_sum _ (stdOrthonormalBasis ℝ E)]
    fun_prop
  exact hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (hH.comp_left (g := fun T : E →L[ℝ] E ↦ T.hilbertSchmidtNorm ^ 2) (by simp))
    (fun y ↦ sq_nonneg _) hHx

end TauCeti
