/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# Integration by parts along a linear coordinate

`ContDiff.integral_comp_clm_mul_lineDerivOp` transfers a line derivative from a test function
to a smooth profile composed with a continuous linear functional.
`ContDiff.integral_comp_clm_mul_iterate_lineDerivOp` iterates this identity.
-/

public section

open MeasureTheory LineDeriv TauCeti
open scoped Distributions

namespace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {U : TopologicalSpace.Opens E}

/-- **Integration by parts against a ridge function.** For a continuously differentiable
`h : ℝ → ℝ`, a functional `L`, a vector `v`, and a test function `g`,
`∫ h(L x) ∂ᵥg(x) dμ = -L v ∫ h'(L x) g(x) dμ` for an additive Haar measure `μ`. -/
theorem integral_comp_clm_mul_lineDerivOp {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (L : E →L[ℝ] ℝ) (v : E)
    (g : 𝓓(U, ℝ)) :
    ∫ x, h (L x) * ∂_{v} g x ∂μ = -(L v * ∫ x, deriv h (L x) * g x ∂μ) := by
  rcases g.hasCompactSupport.eq_zero_or_finiteDimensional ℝ g.continuous with hg0 | _
  · simp [TestFunction.lineDerivOp_apply, hg0]
  have hw := (hasWeakLineDerivOn_comp_of_hasDerivAt (μ := μ) (Ω := U) (v := v) L
    (hh.continuous_deriv le_rfl) fun t => (hh.differentiable one_ne_zero t).hasDerivAt
    ).integral_lineDeriv_smul_eq_neg_integral_smul g
  simp only [smul_eq_mul, ← TestFunction.lineDerivOp_apply] at hw
  simpa only [mul_comm (h _), mul_comm (deriv h _), mul_left_comm _ (L v),
    integral_const_mul] using hw

/-- **Repeated integration by parts against a ridge function.** For an `n` times continuously
differentiable `h : ℝ → ℝ`, a functional `L`, a vector `v`, and a test function `g`,
`∫ h(L x) ∂ᵥⁿg(x) dμ = (-L v)ⁿ ∫ h⁽ⁿ⁾(L x) g(x) dμ` for an additive Haar measure `μ`. -/
theorem integral_comp_clm_mul_iterate_lineDerivOp {n : ℕ} {h : ℝ → ℝ} (hh : ContDiff ℝ n h)
    (L : E →L[ℝ] ℝ) (v : E) (g : 𝓓(U, ℝ)) :
    ∫ x, h (L x) * (∂_{v})^[n] g x ∂μ =
      (-L v) ^ n * ∫ x, iteratedDeriv n h (L x) * g x ∂μ := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    have h1 : ContDiff ℝ 1 (iteratedDeriv n h) := by
      rw [iteratedDeriv_eq_iterate]
      exact_mod_cast ContDiff.iterate_deriv' 1 n (by rwa [Nat.add_comm 1 n])
    rw [Function.iterate_succ_apply, ih (hh.of_le (by exact_mod_cast n.le_succ)),
      integral_comp_clm_mul_lineDerivOp h1, ← iteratedDeriv_succ, pow_succ]
    ring

end ContDiff
