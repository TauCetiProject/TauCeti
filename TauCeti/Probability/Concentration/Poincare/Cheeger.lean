/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.CheegerConstant
public import TauCeti.Probability.Concentration.Poincare.Constant
import TauCeti.Analysis.Calculus.FDeriv.Lipschitz.LocalLipschitzConstant
import TauCeti.Probability.Concentration.Poincare.CompactSupport

/-!
# The Maz'ya–Cheeger inequality for the Poincaré constant

On a finite-dimensional real normed space, the optimal Poincaré constant of every Borel probability
measure `μ` is at most `4 / h(μ)²`, where `h(μ)` is the Cheeger constant
`MeasureTheory.Measure.cheegerConstant μ`. An isoperimetric inequality for `μ` thus gives a spectral
gap. The measure may be singular and may have atoms. Both sides take values in `[0, ∞]`: a measure
with Cheeger constant `0` is not constrained, and one with Cheeger constant `∞` has Poincaré
constant `0`.

The smooth-test Poincaré inequality only has to be checked on compactly supported smooth functions.
These are Lipschitz, and their local Lipschitz constant is the norm of the derivative, so that
Cheeger's inequality `LipschitzWith.cheegerConstant_sq_mul_evariance_le` applies to them.

## Main results

* `MeasureTheory.Measure.poincareConstant_le_four_div_cheegerConstant_sq`: `C_P(μ) ≤ 4 / h(μ)²`.
* `MeasureTheory.Measure.poincareInequality_of_le_cheegerConstant`: if `0 < c ≤ h(μ)`, then `μ`
  satisfies the Poincaré inequality with constant `4 / c²`.

## References

* J. Cheeger, *A lower bound for the smallest eigenvalue of the Laplacian*, Problems in Analysis,
  Princeton Univ. Press (1970), 195--199.
* V. G. Maz'ya, *Sobolev spaces*, Springer (1985).
* S. Brazitikos, A. Giannopoulos, P. Valettas, B.-H. Vritsiou, *Geometry of isotropic convex
  bodies*, Amer. Math. Soc. (2014).
-/

public section

open MeasureTheory ProbabilityTheory TauCeti
open scoped ContDiff ENNReal NNReal

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsZeroOrProbabilityMeasure μ]

omit [FiniteDimensional ℝ E] in
/-- Cheeger's inequality for a smooth function with compact support. -/
private theorem cheegerConstant_sq_mul_ofReal_variance_le {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    cheegerConstant μ ^ 2 * ENNReal.ofReal (variance f μ) ≤
      4 * ENNReal.ofReal (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ) := by
  obtain ⟨K, hK⟩ := (hf.of_le (by simp)).lipschitzWith_of_hasCompactSupport hc one_ne_zero
  have hL2 : MemLp (fderiv ℝ f) 2 μ :=
    (hf.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hc.fderiv ℝ)
  have h := hK.cheegerConstant_sq_mul_evariance_le (μ := μ)
  simp_rw [((hf.differentiable (by simp)) _).localLipschitzConstant_eq] at h
  rw [(hf.continuous.memLp_of_hasCompactSupport hc).ofReal_variance_eq,
    ofReal_integral_eq_lintegral_ofReal hL2.integrable_norm_pow' (.of_forall fun x ↦ by positivity)]
  simpa [ENNReal.ofReal_pow, ofReal_norm] using h

/-- **The Maz'ya–Cheeger inequality.** The optimal Poincaré constant of a probability measure on a
finite-dimensional real normed space is at most `4 / h(μ)²`, where `h(μ)` is the Cheeger constant.
The zero measure, for which both sides are `0`, is allowed: `μ` can be a conditional measure
`ProbabilityTheory.cond ν s` with `ν s = 0`. -/
theorem poincareConstant_le_four_div_cheegerConstant_sq (μ : Measure E)
    [IsZeroOrProbabilityMeasure μ] :
    poincareConstant μ ≤ 4 / cheegerConstant μ ^ 2 := by
  rcases eq_or_ne (cheegerConstant μ) 0 with h0 | h0
  · simp [h0, ENNReal.div_zero]
  have hr : 4 / cheegerConstant μ ^ 2 ≠ ⊤ := ENNReal.div_ne_top (by simp) (pow_ne_zero 2 h0)
  rw [← ENNReal.coe_toNNReal hr, poincareConstant_le_iff,
    poincareInequality_iff_forall_hasCompactSupport]
  intro f hf hc
  have h : ENNReal.ofReal (variance f μ) ≤
      4 / cheegerConstant μ ^ 2 * ENNReal.ofReal (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ) := by
    rw [← ENNReal.mul_div_right_comm, ENNReal.le_div_iff_mul_le (.inl (pow_ne_zero 2 h0))
      (.inr (by finiteness)), mul_comm]
    exact cheegerConstant_sq_mul_ofReal_variance_le hf hc
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul NNReal.zero_le_coe,
    ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal hr]
  exact h

/-- A positive lower bound `c` on the Cheeger constant gives the Poincaré inequality with constant
`4 / c²`. -/
theorem poincareInequality_of_le_cheegerConstant {c : ℝ} (hc : 0 < c)
    (h : ENNReal.ofReal c ≤ cheegerConstant μ) : PoincareInequality μ (4 / c ^ 2) := by
  rw [← Real.coe_toNNReal (4 / c ^ 2) (by positivity), ← poincareConstant_le_iff]
  refine (poincareConstant_le_four_div_cheegerConstant_sq μ).trans ?_
  rw [ENNReal.ofNNReal_toNNReal]
  calc 4 / cheegerConstant μ ^ 2 ≤ 4 / ENNReal.ofReal c ^ 2 := by gcongr
    _ = ENNReal.ofReal (4 / c ^ 2) := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow hc.le, ENNReal.ofReal_ofNat]

end MeasureTheory.Measure
