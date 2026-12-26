/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.Analysis.SpecialFunctions.Pow.Exp.ENorm

/-!
# The integral of a power of a norm is bounded by that of its exponential

For `0 ≤ q` and `0 < σ`, the lower Lebesgue integral of `‖g‖ ^ q` is at most `(q / σ) ^ q` times
that of `exp (σ ‖g‖)`, for every measure and every function `g`, measurable or not
(`TauCeti.lintegral_enorm_rpow_le_ofReal_mul_lintegral_ofReal_exp`). The pointwise bound is
`TauCeti.enorm_rpow_le_ofReal_mul_ofReal_exp`.
-/

public section

namespace TauCeti

open MeasureTheory
open scoped ENNReal

variable {α E : Type*} [SeminormedAddCommGroup E] {q σ : ℝ}

/-- For `0 ≤ q` and `0 < σ`, the lower Lebesgue integral of `‖g‖ ^ q` is at most `(q / σ) ^ q` times
that of `exp (σ ‖g‖)`, for every measure and every function `g`, measurable or not. -/
theorem lintegral_enorm_rpow_le_ofReal_mul_lintegral_ofReal_exp [MeasurableSpace α] {μ : Measure α}
    (g : α → E) (hq : 0 ≤ q) (hσ : 0 < σ) :
    ∫⁻ x, ‖g x‖ₑ ^ q ∂μ ≤
      ENNReal.ofReal ((q / σ) ^ q) * ∫⁻ x, ENNReal.ofReal (Real.exp (σ * ‖g x‖)) ∂μ :=
  (lintegral_mono fun x ↦ enorm_rpow_le_ofReal_mul_ofReal_exp (g x) hq hσ).trans_eq
    (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)

end TauCeti
