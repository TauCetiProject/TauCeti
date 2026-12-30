/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import TauCeti.Analysis.Sobolev.WeakDeriv.Iterated.Basic

/-!
# Integration by parts along a linear coordinate

These formulas compute integrals of ridge functions `x ↦ h (L x)` against derivatives of
test functions. `ContDiff.integral_iteratedLineDerivOp_smul_comp_clm` transfers mixed line
derivatives to the profile `h`. For repeated differentiation in a single direction `v`,
`ContDiff.integral_iterate_lineDerivOp_smul_comp_clm` gives the factor `(-L v) ^ n`.
-/

public section

open MeasureTheory LineDeriv TauCeti
open scoped Distributions

namespace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : ℝ → F}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {U : TopologicalSpace.Opens E}

/-- Integration by parts in the directions `v` against a smooth profile composed with `L`.
Each derivative transferred to the profile contributes a factor `-L (v i)`. -/
theorem integral_iteratedLineDerivOp_smul_comp_clm {n : ℕ} (hh : ContDiff ℝ n h)
    (L : E →L[ℝ] ℝ) (v : Fin n → E) (g : 𝓓(U, ℝ)) :
    ∫ x, (∂^{v} g) x • h (L x) ∂μ =
      ((-1 : ℝ) ^ n * ∏ i, L (v i)) • ∫ x, g x • iteratedDeriv n h (L x) ∂μ := by
  by_cases hF : CompleteSpace F
  case neg => simp [integral_of_not_completeSpace hF]
  rcases g.hasCompactSupport.eq_zero_or_finiteDimensional ℝ g.continuous with hg0 | _
  · have hg : g = 0 := DFunLike.coe_injective hg0
    simp [hg, iteratedLineDerivOp_zero]
  have hw := (hh.comp L.contDiff).contDiffOn.hasWeakIteratedLineDerivOn_iteratedFDeriv
    (μ := μ) (Ω := U) v
  rw [mul_smul]
  simpa only [L.iteratedFDeriv_comp_right hh _ le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
    smul_comm _ (∏ i, L (v i)), integral_smul,
    Function.comp_apply] using hw.integral_iteratedLineDerivOp_smul_eq_neg_one_pow_smul g

/-- **Repeated integration by parts against a ridge function.** For an `n` times continuously
differentiable `h : ℝ → F`, a functional `L`, a vector `v`, and a test function `g`,
`∫ ∂ᵥⁿg(x) • h(L x) dμ = (-L v)ⁿ • ∫ g(x) • h⁽ⁿ⁾(L x) dμ`. -/
theorem integral_iterate_lineDerivOp_smul_comp_clm {n : ℕ} (hh : ContDiff ℝ n h)
    (L : E →L[ℝ] ℝ) (v : E) (g : 𝓓(U, ℝ)) :
    ∫ x, (∂_{v})^[n] g x • h (L x) ∂μ =
      (-L v) ^ n • ∫ x, g x • iteratedDeriv n h (L x) ∂μ := by
  rw [neg_pow]
  simpa only [iteratedLineDerivOp_const_eq_iter_lineDerivOp, Fin.prod_const] using
    hh.integral_iteratedLineDerivOp_smul_comp_clm (μ := μ) L (fun _ : Fin n => v) g

end ContDiff
