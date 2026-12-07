/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompactSupport
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Inner

/-!
# Positivity of the Hessian energy

The Hessian energy of a function `φ` on a finite-dimensional real inner product space is
`∫ ‖D²φ‖_HS² dμ`, with the pointwise Hilbert–Schmidt norm of the Hessian operator. On a space of
positive dimension, a nonzero compactly supported `C²` function has a nonzero second derivative at
some point. Its Hessian is continuous with compact support, so its Hessian energy is positive.

## Main statements

* `ContDiff.integral_sq_hilbertSchmidtNorm_hessianOperator_pos`: on a space of positive
  dimension, a nonzero compactly supported `C²` function `φ` has `0 < ∫ ‖D²φ‖_HS² dμ` for every
  measure `μ` that is positive on open sets and finite on compact sets.
-/

public section

open MeasureTheory ContinuousLinearMap TauCeti
open scoped Gradient

namespace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}
  [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {φ : E → ℝ}

/-- **The Hessian energy of a nonzero test function is positive.** On a space of positive
dimension, a nonzero compactly supported `C²` function `φ` has `0 < ∫ ‖D²φ‖_HS² dμ`, with the
pointwise Hilbert–Schmidt norm, for every measure `μ` that is positive on open sets and finite on
compact sets. -/
theorem integral_sq_hilbertSchmidtNorm_hessianOperator_pos (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) (hne : φ ≠ 0) :
    0 < ∫ x, (hessianOperator φ x).hilbertSchmidtNorm ^ 2 ∂μ := by
  -- Some second derivative of `φ`, hence some Hessian, is nonzero.
  obtain ⟨x, hx⟩ := hc.exists_iteratedFDeriv_ne_zero (n := 2) hφ hne
  have hH : HasCompactSupport (hessianOperator φ) := by
    simpa only [← funext (fderiv_gradient φ)] using hc.gradient.fderiv (𝕜 := ℝ)
  have hHx : (hessianOperator φ x).hilbertSchmidtNorm ^ 2 ≠ 0 := by
    rw [← hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm, Ne,
      hilbertSchmidtInner_self_eq_zero_iff]
    refine fun h ↦ hx (ContinuousMultilinearMap.ext fun m ↦ ?_)
    rw [iteratedFDeriv_two_apply, ← inner_hessianOperator_left, h, zero_apply, inner_zero_left,
      _root_.zero_apply]
  have hcont : Continuous fun y ↦ (hessianOperator φ y).hilbertSchmidtNorm ^ 2 :=
    (continuous_hilbertSchmidtNorm.comp
      (hφ.contDiff_hessianOperator (m := 0) (by norm_num)).continuous).pow 2
  exact hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (hH.comp_left (g := fun T : E →L[ℝ] E ↦ T.hilbertSchmidtNorm ^ 2) (by simp))
    (fun y ↦ sq_nonneg _) hHx

end ContDiff
