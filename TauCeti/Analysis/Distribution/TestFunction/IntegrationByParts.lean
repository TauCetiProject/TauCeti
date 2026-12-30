/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Iterated.Basic

/-!
# Integration by parts along a linear coordinate

`ContDiff.integral_iterate_lineDerivOp_smul_comp_clm` transfers repeated line derivatives
from a test function to a smooth profile composed with a continuous linear functional.
-/

public section

open MeasureTheory LineDeriv TauCeti
open scoped Distributions

namespace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : ℝ → F}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {U : TopologicalSpace.Opens E}

/-- **Repeated integration by parts against a ridge function.** For an `n` times continuously
differentiable `h : ℝ → F`, a functional `L`, a vector `v`, and a test function `g`,
`∫ ∂ᵥⁿg(x) • h(L x) dμ = (-L v)ⁿ • ∫ g(x) • h⁽ⁿ⁾(L x) dμ`. -/
theorem integral_iterate_lineDerivOp_smul_comp_clm {n : ℕ} (hh : ContDiff ℝ n h)
    (L : E →L[ℝ] ℝ) (v : E) (g : 𝓓(U, ℝ)) :
    ∫ x, (∂_{v})^[n] g x • h (L x) ∂μ =
      (-L v) ^ n • ∫ x, g x • iteratedDeriv n h (L x) ∂μ := by
  by_cases hF : CompleteSpace F
  case neg => simp [integral_of_not_completeSpace hF]
  rcases g.hasCompactSupport.eq_zero_or_finiteDimensional ℝ g.continuous with hg0 | _
  · have hg : g = 0 := DFunLike.coe_injective hg0
    rw [hg, Function.iterate_fixed (show ∂_{v} (0 : 𝓓(U, ℝ)) = 0 by simp)]
    simp
  have hw := (hh.comp L.contDiff).contDiffOn.hasWeakIteratedLineDerivOn_iteratedFDeriv
    (μ := μ) (Ω := U) (fun _ : Fin n => v)
  rw [neg_pow, mul_smul]
  simpa only [iteratedLineDerivOp_const_eq_iter_lineDerivOp,
    L.iteratedFDeriv_comp_right hh _ le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
    Fin.prod_const, smul_comm _ (L v ^ n), integral_smul,
    Function.comp_apply] using hw.integral_iteratedLineDerivOp_smul_eq_neg_one_pow_smul g

end ContDiff
