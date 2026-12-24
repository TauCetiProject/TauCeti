/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
public import TauCeti.Analysis.ODE.DysonSeries
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Compactly supported solutions of linear equations on the line

Let `B` be a smooth family of bounded operators on a Banach space `E` and `Ψ` its Dyson series, the
solution of `Ψ' = Ψ B` with `Ψ(0) = 1`. For a test function `η` on the line with values in `E`, the
equation `ξ' + B ξ = η` has a compactly supported smooth solution `ξ` if and only if
`∫ Ψ(s) η(s) ds = 0`.

Indeed `(Ψ ξ)' = Ψ (ξ' + B ξ)`, so the integral of `Ψ η` vanishes when `ξ` has compact support.
Conversely, if the integral vanishes then `Ψ η` has a compactly supported primitive `g`, and
`ξ = Ψ⁻¹ g` solves the equation, since `Ψ` takes invertible values.

So the image of `ξ ↦ ξ' + B ξ` on test functions is cut out by the single `E`-valued condition
`∫ Ψ η = 0`: when `E` is finite dimensional it has codimension at most `dim E`, whatever the
behaviour of `B` at infinity. This bounds the codimension of the closure of the range of any
continuous extension of the operator to completions of the test functions
(`TauCeti.DegenerateEndWeight.finrank_quotient_closure_range_le_of_apply_toWeightedSobolev`).

## Main results

* `TauCeti.integral_deriv_smul_dysonSeries_eq_neg`: `∫ ψ' Ψ ξ = -∫ ψ Ψ (ξ' + B ξ)` for a `C¹`
  function `ψ`.
* `TauCeti.integral_dysonSeries_lineDerivOp_add_eq_zero`: `∫ Ψ (ξ' + B ξ) = 0`.
* `TauCeti.exists_lineDerivOp_add_bilinLeftCLM_eq_iff`: the criterion for a compactly supported
  solution.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Distributions LineDeriv Set
open scoped ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : ℝ → E →L[ℝ] E}

/-- The value of `ξ' + B ξ` at a point, for a test function `ξ` on the line. -/
theorem lineDerivOp_add_bilinLeftCLM_apply (hB : ContDiff ℝ ∞ B) (ξ : 𝓓((⊤ : Opens ℝ), E))
    (s : ℝ) :
    (∂_{(1 : ℝ)} ξ + TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hB ξ) s =
      deriv ξ s + B s (ξ s) := by
  simp only [add_apply, TestFunction.lineDerivOp_one_apply_eq_deriv,
    TestFunction.bilinLeftCLM_apply, ContinuousLinearMap.apply_apply]

variable [CompleteSpace E]

/-- **Integration by parts against the Dyson series** `Ψ` of `B`: since `(Ψ ξ)' = Ψ (ξ' + B ξ)`,
`∫ ψ' Ψ ξ = -∫ ψ Ψ (ξ' + B ξ)` for a test function `ξ` and a `C¹` function `ψ`. -/
theorem integral_deriv_smul_dysonSeries_eq_neg (hB : ContDiff ℝ ∞ B) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (ξ : 𝓓((⊤ : Opens ℝ), E)) :
    ∫ s, deriv ψ s • dysonSeries B s (ξ s) = -∫ s, ψ s • dysonSeries B s
      ((∂_{(1 : ℝ)} ξ + TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hB ξ) s) := by
  have hΨ : ContDiff ℝ ∞ (dysonSeries B) := by simpa using contDiff_dysonSeries (n := ⊤) hB
  have hd (s : ℝ) := (hasDerivAt_dysonSeries_apply hB.continuous
    ((ξ.contDiff.differentiable (by simp)) s).hasDerivAt).deriv
  have h := integral_smul_deriv_eq_neg_integral_deriv_smul_of_hasCompactSupport
    (fun _ _ ↦ hψ.contDiffAt) ((hΨ.clm_apply ξ.contDiff).of_le (by simp))
    (ξ.hasCompactSupport.mono fun s hs h0 ↦ hs (by simp [h0]))
  simp only [hd] at h
  simp only [lineDerivOp_add_bilinLeftCLM_apply, h, neg_neg]

/-- **The equation `ξ' + B ξ = η` forces `∫ Ψ η = 0` when `ξ` has compact support**, for the
Dyson series `Ψ` of `B`. -/
theorem integral_dysonSeries_lineDerivOp_add_eq_zero (hB : ContDiff ℝ ∞ B)
    (ξ : 𝓓((⊤ : Opens ℝ), E)) :
    ∫ s, dysonSeries B s
      ((∂_{(1 : ℝ)} ξ + TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hB ξ) s) = 0 := by
  simpa using integral_deriv_smul_dysonSeries_eq_neg hB (contDiff_const (c := (1 : ℝ))) ξ

/-- **Compactly supported solutions of a linear equation on the line.** For a smooth family `B` of
bounded operators with Dyson series `Ψ` (`Ψ' = Ψ B`, `Ψ(0) = 1`) and a test function `η`, the
equation `ξ' + B ξ = η` has a solution among the test functions if and only if `∫ Ψ η = 0`. -/
theorem exists_lineDerivOp_add_bilinLeftCLM_eq_iff (hB : ContDiff ℝ ∞ B)
    (η : 𝓓((⊤ : Opens ℝ), E)) :
    (∃ ξ : 𝓓((⊤ : Opens ℝ), E),
      ∂_{(1 : ℝ)} ξ + TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hB ξ = η) ↔
      ∫ s, dysonSeries B s (η s) = 0 := by
  refine ⟨fun ⟨ξ, hξ⟩ ↦ hξ ▸ integral_dysonSeries_lineDerivOp_add_eq_zero hB ξ, fun h ↦ ?_⟩
  have hΨ : ContDiff ℝ ∞ (dysonSeries B) := by simpa using contDiff_dysonSeries (n := ⊤) hB
  have hΦ : ContDiff ℝ ∞ (dysonSeriesLeft (-B)) := by
    simpa using contDiff_dysonSeriesLeft (n := ⊤) (p := -B) hB.neg
  have hinv (s : ℝ) : dysonSeriesLeft (-B) s * dysonSeries B s = 1 := by
    simpa using dysonSeriesLeft_mul_dysonSeries_neg hB.continuous.neg s
  have hΨηc : HasCompactSupport fun s ↦ dysonSeries B s (η s) :=
    η.hasCompactSupport.mono fun s hs h0 ↦ hs (by simp [h0])
  -- a compactly supported primitive `g` of `Ψ η`
  obtain ⟨R, hR⟩ := hΨηc.isCompact.isBounded.subset_ball 0
  rw [Real.ball_eq_Ioo] at hR
  obtain ⟨g, hg, hgs, hgd⟩ :=
    (hΨ.clm_apply η.contDiff).exists_contDiff_deriv_eq_of_integral_eq_zero (n := ⊤) hR h
  have hg' : ContDiff ℝ ∞ g := by simpa using hg
  have hgc : HasCompactSupport g :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport g) (hgs.trans Ioo_subset_Icc_self)
  -- the solution `ξ = Ψ⁻¹ g`
  let ξ : 𝓓((⊤ : Opens ℝ), E) := ⟨fun s ↦ dysonSeriesLeft (-B) s (g s), hΦ.clm_apply hg',
    hgc.mono fun s hs h0 ↦ hs (by simp [h0]), by simp⟩
  refine ⟨ξ, TestFunction.ext fun s ↦ ?_⟩
  have hξ : HasDerivAt ξ (-(B s (ξ s)) + dysonSeriesLeft (-B) s (deriv g s)) s :=
    (hasDerivAt_dysonSeriesLeft hB.continuous.neg s).clm_apply
      ((hg'.differentiable (by simp)) s).hasDerivAt
  rw [lineDerivOp_add_bilinLeftCLM_apply, hξ.deriv, hgd, neg_add_cancel_comm,
    ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, hinv,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]

end TauCeti
