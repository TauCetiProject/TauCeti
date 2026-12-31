/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Lower bounds for norms in `Lᵖ`

Let `μ` be a nonzero finite measure and `p ≠ 0`. A function whose norm is almost everywhere at least
`c` has `Lᵖ` norm at least `μ(Ω)^{1/p} c` (`MeasureTheory.Lp.le_norm_of_ae_le_norm`). This is the
counterpart of Mathlib's upper bound `MeasureTheory.Lp.norm_le_of_ae_bound`.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Lp

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : Measure Ω} {p : ℝ≥0∞}

/-- **An almost everywhere lower bound of the norm bounds the `Lᵖ` norm from below.** If `c ≤ ‖f ω‖`
for almost every `ω`, and `μ` is a nonzero finite measure, then `μ(Ω)^{1/p} c ≤ ‖f‖` for every
`p ≠ 0`. For `p = ∞` the factor `μ(Ω)^{1/p}` is one, as it is on a probability space. -/
theorem le_norm_of_ae_le_norm [IsFiniteMeasure μ] [NeZero μ] (hp : p ≠ 0) {f : Lp E p μ} {c : ℝ}
    (hc : ∀ᵐ ω ∂μ, c ≤ ‖f ω‖) : measureUnivNNReal μ ^ p.toReal⁻¹ * c ≤ ‖f‖ := by
  have hle := TauCeti.mul_rpow_le_eLpNorm_of_ae_le hp .univ (NeZero.ne (μ Set.univ))
    (hc.mono fun ω hω _ ↦ (ENNReal.ofReal_le_ofReal hω).trans_eq (ofReal_norm (f ω)))
  have hμ : ENNReal.ofReal (measureUnivNNReal μ ^ p.toReal⁻¹) = μ Set.univ ^ (1 / p.toReal) := by
    simp [← ENNReal.ofReal_rpow_of_nonneg]
  rwa [Lp.norm_def, ← ENNReal.ofReal_le_iff_le_toReal (Lp.eLpNorm_ne_top f), mul_comm,
    ENNReal.ofReal_mul' (by positivity), hμ]

end MeasureTheory.Lp
