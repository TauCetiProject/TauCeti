/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# Integration by parts along a linear coordinate

`ContDiff.integral_lineDerivOp_smul_comp_clm` transfers a line derivative from a test function
to a smooth profile composed with a continuous linear functional.
`ContDiff.integral_iterate_lineDerivOp_smul_comp_clm` iterates this identity.
-/

public section

open MeasureTheory LineDeriv TauCeti
open scoped Distributions

namespace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : ℝ → F}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {U : TopologicalSpace.Opens E}

/-- **Integration by parts against a ridge function.** For a continuously differentiable
`h : ℝ → F`, a functional `L`, a vector `v`, and a test function `g`,
`∫ ∂ᵥg(x) • h(L x) dμ = -L v • ∫ g(x) • h'(L x) dμ`. -/
theorem integral_lineDerivOp_smul_comp_clm (hh : ContDiff ℝ 1 h) (L : E →L[ℝ] ℝ) (v : E)
    (g : 𝓓(U, ℝ)) :
    ∫ x, ∂_{v} g x • h (L x) ∂μ = -(L v • ∫ x, g x • deriv h (L x) ∂μ) := by
  by_cases hF : CompleteSpace F
  case neg => simp [integral_of_not_completeSpace hF]
  rcases g.hasCompactSupport.eq_zero_or_finiteDimensional ℝ g.continuous with hg0 | _
  · simp [TestFunction.lineDerivOp_apply, hg0]
  have hw := (hasWeakLineDerivOn_comp_of_hasDerivAt (μ := μ) (Ω := U) (v := v) L
    (hh.continuous_deriv le_rfl) fun t => (hh.differentiable one_ne_zero t).hasDerivAt
    ).integral_lineDeriv_smul_eq_neg_integral_smul g
  simpa only [← TestFunction.lineDerivOp_apply, smul_comm _ (L v), integral_smul] using hw

/-- **Repeated integration by parts against a ridge function.** For an `n` times continuously
differentiable `h : ℝ → F`, a functional `L`, a vector `v`, and a test function `g`,
`∫ ∂ᵥⁿg(x) • h(L x) dμ = (-L v)ⁿ • ∫ g(x) • h⁽ⁿ⁾(L x) dμ`. -/
theorem integral_iterate_lineDerivOp_smul_comp_clm {n : ℕ} (hh : ContDiff ℝ n h)
    (L : E →L[ℝ] ℝ) (v : E) (g : 𝓓(U, ℝ)) :
    ∫ x, (∂_{v})^[n] g x • h (L x) ∂μ =
      (-L v) ^ n • ∫ x, g x • iteratedDeriv n h (L x) ∂μ := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    have h1 : ContDiff ℝ 1 (iteratedDeriv n h) :=
      hh.iteratedDeriv_right (by exact_mod_cast (Nat.add_comm 1 n).le)
    rw [Function.iterate_succ_apply, ih (hh.of_le (by exact_mod_cast n.le_succ)),
      integral_lineDerivOp_smul_comp_clm h1, ← iteratedDeriv_succ, pow_succ,
      mul_smul, neg_smul]

end ContDiff
