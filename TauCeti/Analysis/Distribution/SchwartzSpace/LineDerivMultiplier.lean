/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import TauCeti.Analysis.Sobolev.DerivativeUnbounded

/-!
# The symbol `⟪ξ, m⟫` is not an `Lᵖ` Fourier multiplier

Let `E` be a finite-dimensional real inner product space and `m ≠ 0` a vector of `E`. The Fourier
multiplier with the linear symbol `ξ ↦ ⟪ξ, m⟫` is, up to the factor `2πi`, the directional
derivative `∂ₘ` (`SchwartzMap.lineDeriv_eq_fourierMultiplierCLM`). Since `∂ₘ` is unbounded in
every `Lᵖ` seminorm (`TauCeti.not_exists_eLpNorm_fderiv_apply_le_const_mul_eLpNorm`), so is this
multiplier: for no exponent `p ≠ 0`, including `p = 1` and `p = ∞`, is there a constant `C` with

`‖𝓕⁻ (⟪·, m⟫ • 𝓕 f)‖_p ≤ C ‖f‖_p`

for every Schwartz function `f` (`SchwartzMap.not_exists_eLpNorm_fourierMultiplierCLM_inner_le`).
On the real line the symbol is `m(ξ) = ξ`
(`SchwartzMap.not_exists_eLpNorm_fourierMultiplierCLM_id_le`). This is consistent with the
Mihlin–Hörmander multiplier theorem
(`SchwartzMap.exists_eLpNorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le`), whose hypothesis
of order zero asks the symbol to be bounded, which `⟪ξ, m⟫` is not.

## Main declarations

* `SchwartzMap.not_exists_eLpNorm_fourierMultiplierCLM_inner_le`: the multiplier with symbol
  `⟪ξ, m⟫`, `m ≠ 0`, is unbounded in every `Lᵖ` seminorm.
* `SchwartzMap.not_exists_eLpNorm_fourierMultiplierCLM_id_le`: on `ℝ`, the multiplier with symbol
  `ξ` is unbounded in every `Lᵖ` seminorm.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Section 2.5 and Theorem 6.2.7.
-/

public section

namespace SchwartzMap

open MeasureTheory Real
open scoped ENNReal NNReal SchwartzMap LineDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [Nontrivial F]

/-- **The linear symbol `⟪ξ, m⟫` is not an `Lᵖ` Fourier multiplier.** For `m ≠ 0` and every
exponent `p ≠ 0`, including `p = ∞`, there is no constant `C` with
`‖𝓕⁻ (⟪·, m⟫ • 𝓕 f)‖_p ≤ C ‖f‖_p` for every Schwartz function `f`. -/
theorem not_exists_eLpNorm_fourierMultiplierCLM_inner_le {m : E} (hm : m ≠ 0) {p : ℝ≥0∞}
    (hp₀ : p ≠ 0) :
    ¬ ∃ C : ℝ≥0, ∀ f : 𝓢(E, F),
      eLpNorm (fourierMultiplierCLM F (inner ℝ · m) f) p μ ≤ C * eLpNorm f p μ := by
  rintro ⟨C, hC⟩
  -- A bound on the multiplier bounds `∂ₘ = 2πi T` on the smooth compactly supported functions.
  refine TauCeti.not_exists_eLpNorm_fderiv_apply_le_const_mul_eLpNorm μ (F := F) hm hp₀
    (k := ⊤) ⟨‖(2 * π * Complex.I : ℂ)‖₊ * C, fun u hu hus => ?_⟩
  set f : 𝓢(E, F) := hus.toSchwartzMap hu
  have hfu : (f : E → F) = u := by
    ext x
    simp [f]
  have hf : (fun x => fderiv ℝ u x m) =
      (2 * π * Complex.I) • ⇑(fourierMultiplierCLM F (inner ℝ · m) f) := by
    funext x
    rw [Pi.smul_apply, ← smul_apply, ← lineDeriv_eq_fourierMultiplierCLM,
      lineDerivOp_apply_eq_fderiv, hfu]
  calc eLpNorm (fun x => fderiv ℝ u x m) p μ
      = ‖(2 * π * Complex.I : ℂ)‖₊ * eLpNorm (fourierMultiplierCLM F (inner ℝ · m) f) p μ := by
        rw [hf, eLpNorm_const_smul, eNorm_eq_nnNorm]
    _ ≤ ‖(2 * π * Complex.I : ℂ)‖₊ * (C * eLpNorm u p μ) := by
        rw [← hfu]
        gcongr
        exact hC f
    _ = ↑(‖(2 * π * Complex.I : ℂ)‖₊ * C) * eLpNorm u p μ := by
        rw [ENNReal.coe_mul]
        ring

/-- **The symbol `ξ` is not an `Lᵖ` Fourier multiplier on `ℝ`.** For every exponent `p ≠ 0`,
including `p = ∞`, there is no constant `C` with `‖𝓕⁻ (ξ • 𝓕 f)‖_p ≤ C ‖f‖_p` for every Schwartz
function `f` on the real line. -/
theorem not_exists_eLpNorm_fourierMultiplierCLM_id_le (μ : Measure ℝ) [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} (hp₀ : p ≠ 0) :
    ¬ ∃ C : ℝ≥0, ∀ f : 𝓢(ℝ, F),
      eLpNorm (fourierMultiplierCLM F (fun ξ : ℝ => ξ) f) p μ ≤ C * eLpNorm f p μ := by
  simpa [Real.inner_apply] using
    not_exists_eLpNorm_fourierMultiplierCLM_inner_le μ (F := F) one_ne_zero hp₀

end SchwartzMap
