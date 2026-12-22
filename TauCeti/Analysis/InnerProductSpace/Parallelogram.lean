/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# The parallelogram law in `ℝ≥0∞`

Mathlib states the parallelogram law `‖x + y‖² + ‖x - y‖² = 2 (‖x‖² + ‖y‖²)` for the real norm
(`parallelogram_law_with_norm`) and the `ℝ≥0` norm (`parallelogram_law_with_nnNorm`). This file
adds the extended-norm form, the shape in which it enters lower Lebesgue integrals such as energy
integrals, where no integrability side conditions are wanted, and its integrated form.

## Main declarations

* `TauCeti.parallelogram_law_with_enorm`: the parallelogram law for `‖·‖ₑ`.
* `TauCeti.lintegral_enorm_add_sq_add_enorm_sub_sq`: the parallelogram law integrated against a
  measure, `∫ ‖f + g‖² + ‖f - g‖² = 2 ∫ ‖f‖² + 2 ∫ ‖g‖²`.
-/

public section

namespace TauCeti

variable (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

include 𝕜 in
/-- **The parallelogram law** for the extended norm of an inner product space. -/
theorem parallelogram_law_with_enorm (x y : E) :
    ‖x + y‖ₑ ^ 2 + ‖x - y‖ₑ ^ 2 = 2 * (‖x‖ₑ ^ 2 + ‖y‖ₑ ^ 2) := by
  simp only [eNorm_eq_nnNorm]
  exact_mod_cast congrArg ((↑) : NNReal → ENNReal) (parallelogram_law_with_nnNorm 𝕜 x y)

include 𝕜 in
/-- **The integrated parallelogram law.** For an a.e. strongly measurable `f` and any `g`,
`∫ ‖f + g‖² + ‖f - g‖² = 2 ∫ ‖f‖² + 2 ∫ ‖g‖²` as lower Lebesgue integrals in `ℝ≥0∞`. -/
theorem lintegral_enorm_add_sq_add_enorm_sub_sq {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {f g : α → E} (hf : MeasureTheory.AEStronglyMeasurable f μ) :
    ∫⁻ x, (‖f x + g x‖ₑ ^ 2 + ‖f x - g x‖ₑ ^ 2) ∂μ =
      2 * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ + 2 * ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ := by
  simp_rw [parallelogram_law_with_enorm 𝕜, mul_add]
  rw [MeasureTheory.lintegral_add_left' ((hf.eNorm.pow_const 2).const_mul 2),
    MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
    MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]

end TauCeti
