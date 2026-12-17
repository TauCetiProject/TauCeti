/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Inner

/-!
# The multiplier `ξ (1 + ξ²)^{-1/2}` and the Hilbert transform

On the line, the derivative composed with the Bessel potential of order `-1` is
`∂ J^{-1} = 2πi T`, where `T` is the Fourier multiplier with the bounded symbol
`ξ (1 + ξ²)^{-1/2}` (`TauCeti.besselDerivSymbol`). At high frequencies this symbol tends to
`sign ξ`, the symbol of `i H` with `H` the Hilbert transform, and the difference
`ξ (1 + ξ²)^{-1/2} - sign ξ` (`TauCeti.besselDerivSymbolSubSign`) is at most `(1 + ξ²)⁻¹` in
absolute value (`TauCeti.norm_besselDerivSymbolSubSign_le`). So it is integrable, square
integrable and bounded, and on `L²`

`T = i H + S`

where `S` is the multiplier with this difference as symbol
(`TauCeti.fourierMultiplierCLM_besselDerivSymbol_eq`). This is how the endpoint behaviour of `H`
transfers to `∂ J^{-1}`: `S` maps `L¹ ∩ L²` and `L²` into `L^∞`
(`MeasureTheory.Lp.eLpNorm_fourierMultiplierCLM_top_le_of_memLp_one`,
`MeasureTheory.Lp.eLpNorm_fourierMultiplierCLM_top_le_of_memLp_two`).

## References

* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter V, §3
  (Bessel potentials), and Chapter II, §1 (the Hilbert transform).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- The symbol `ξ (1 + ξ²)^{-1/2}` of `(2πi)⁻¹ ∂ J^{-1}` on the line, in the form in which
`TemperedDistribution.besselPotential_neg_one_lineDerivOp_eq` writes it. -/
abbrev besselDerivSymbol (ξ : ℝ) : ℂ :=
  ((inner ℝ ξ (1 : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)

/-- The symbol `ξ (1 + ξ²)^{-1/2}` is bounded by `1`. -/
theorem memLp_top_besselDerivSymbol : MemLp besselDerivSymbol ∞ volume :=
  (memLp_top_inner_mul_one_add_norm_sq_rpow_neg_half (1 : ℝ) volume).ofReal

/-- The difference `ξ (1 + ξ²)^{-1/2} - sign ξ` between `TauCeti.besselDerivSymbol` and the symbol
`sign ξ` of `i H`, where `H` is the Hilbert transform. -/
def besselDerivSymbolSubSign (ξ : ℝ) : ℂ := besselDerivSymbol ξ - Real.sign ξ

/-- `TauCeti.besselDerivSymbolSubSign` is `TauCeti.besselDerivSymbol` minus `sign ξ`. -/
theorem besselDerivSymbolSubSign_apply (ξ : ℝ) :
    besselDerivSymbolSubSign ξ = besselDerivSymbol ξ - Real.sign ξ :=
  (rfl)

/-- `TauCeti.besselDerivSymbolSubSign` is the complexification of the real function estimated in
`TauCeti.abs_inner_mul_one_add_norm_sq_rpow_neg_half_sub_mul_sign_le` at `v = 1`. -/
private theorem besselDerivSymbolSubSign_eq_ofReal (ξ : ℝ) :
    besselDerivSymbolSubSign ξ =
      ((inner ℝ ξ (1 : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) - 1 * Real.sign ξ : ℝ) : ℂ) := by
  rw [besselDerivSymbolSubSign_apply, besselDerivSymbol]
  push_cast
  ring

/-- The symbol `ξ (1 + ξ²)^{-1/2}` differs from `sign ξ` by at most `(1 + ξ²)⁻¹`. -/
theorem norm_besselDerivSymbolSubSign_le (ξ : ℝ) :
    ‖besselDerivSymbolSubSign ξ‖ ≤ (1 + ξ ^ 2)⁻¹ := by
  rw [besselDerivSymbolSubSign_eq_ofReal, Complex.norm_real, Real.norm_eq_abs]
  simpa using abs_inner_mul_one_add_norm_sq_rpow_neg_half_sub_mul_sign_le 1 ξ

/-- The difference `ξ (1 + ξ²)^{-1/2} - sign ξ` is integrable. -/
theorem memLp_one_besselDerivSymbolSubSign : MemLp besselDerivSymbolSubSign 1 volume := by
  rw [funext besselDerivSymbolSubSign_eq_ofReal]
  exact memLp_one_iff_integrable.2
    (integrable_inner_mul_one_add_norm_sq_rpow_neg_half_sub_mul_sign 1).ofReal

/-- The difference `ξ (1 + ξ²)^{-1/2} - sign ξ` is bounded by `1`. -/
theorem memLp_top_besselDerivSymbolSubSign : MemLp besselDerivSymbolSubSign ∞ volume :=
  memLp_top_of_bound memLp_one_besselDerivSymbolSubSign.aestronglyMeasurable 1
    (ae_of_all _ fun ξ ↦ (norm_besselDerivSymbolSubSign_le ξ).trans
      (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ξ])))

/-- The difference `ξ (1 + ξ²)^{-1/2} - sign ξ` is square integrable. -/
theorem memLp_two_besselDerivSymbolSubSign : MemLp besselDerivSymbolSubSign 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm
    memLp_one_besselDerivSymbolSubSign.aestronglyMeasurable).2
      (integrable_inv_one_add_sq.mono'
        (memLp_one_besselDerivSymbolSubSign.aestronglyMeasurable.norm.pow 2)
        (ae_of_all _ fun ξ ↦ ?_))
  have h := norm_besselDerivSymbolSubSign_le ξ
  have h₁ : (1 + ξ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ξ])
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sq]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h.trans h₁)).trans h

/-- **`T = i H + S`.** On `L²(ℝ)`, the multiplier with symbol `ξ (1 + ξ²)^{-1/2}` is `i` times the
Hilbert transform plus the multiplier with the integrable symbol
`TauCeti.besselDerivSymbolSubSign`. -/
theorem fourierMultiplierCLM_besselDerivSymbol_eq (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.fourierMultiplierCLM ℂ (memLp_top_besselDerivSymbol.toLp _) f =
      Complex.I • rieszTransform ℂ (1 : ℝ) f +
        Lp.fourierMultiplierCLM ℂ (memLp_top_besselDerivSymbolSubSign.toLp _) f := by
  have hσ : memLp_top_besselDerivSymbol.toLp _ =
      Complex.I • rieszSymbolLp (1 : ℝ) + memLp_top_besselDerivSymbolSubSign.toLp _ := by
    refine Lp.ext ?_
    filter_upwards [memLp_top_besselDerivSymbol.coeFn_toLp,
      Lp.coeFn_add (Complex.I • rieszSymbolLp 1) (memLp_top_besselDerivSymbolSubSign.toLp _),
      Lp.coeFn_smul Complex.I (rieszSymbolLp (1 : ℝ)), coeFn_rieszSymbolLp (1 : ℝ),
      memLp_top_besselDerivSymbolSubSign.coeFn_toLp] with ξ h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, Pi.add_apply, h₃, Pi.smul_apply, h₄, h₅, besselDerivSymbolSubSign_apply,
      rieszSymbol_real, smul_eq_mul]
    push_cast
    linear_combination (Real.sign ξ : ℂ) * Complex.I_sq
  rw [hσ, Lp.fourierMultiplierCLM_add, Lp.fourierMultiplierCLM_smul, rieszTransform_def,
    add_apply, smul_apply]

end TauCeti
