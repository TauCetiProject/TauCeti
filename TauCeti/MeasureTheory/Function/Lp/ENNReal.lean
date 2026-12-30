/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.ENNReal

/-!
# Balls of `Lᵖ(μ; ℝ)` and `[0, ∞]`-valued functions

For `1 ≤ p`, the `[0, ∞]`-valued functions with `Lᵖ` seminorm at most `R < ∞` correspond to
elements of the closed ball of radius `R` of the real space `Lᵖ(μ; ℝ)`. In one direction take the
positive part (`MeasureTheory.Lp.eLpNorm_ofReal_le_of_mem_closedBall`), in the other the real values
(`MeasureTheory.Lp.exists_mem_closedBall_ae_eq_toReal`). So weights can be found by compactness or
convexity arguments in `Lᵖ(μ; ℝ)`.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Lp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p R : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The positive part of an element of the closed ball of radius `R` of `Lᵖ(μ; ℝ)`, as a function
with values in `[0, ∞]`, has `Lᵖ` seminorm at most `R`. -/
theorem eLpNorm_ofReal_le_of_mem_closedBall {u : Lp ℝ p μ}
    (hu : u ∈ Metric.closedBall 0 R.toReal) :
    eLpNorm (fun x ↦ ENNReal.ofReal (u x)) p μ ≤ R := by
  refine (eLpNorm_ofReal_le u).trans ?_
  rw [← Lp.eNorm_def, ← ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal (mem_closedBall_zero_iff.1 hu)).trans ENNReal.ofReal_toReal_le

/-- The real values of a `[0, ∞]`-valued function with `Lᵖ` seminorm at most `R < ∞` are represented
by an element of the closed ball of radius `R` of `Lᵖ(μ; ℝ)`. -/
theorem exists_mem_closedBall_ae_eq_toReal (hR : R ≠ ∞) {f : α → ℝ≥0∞} (hf : eLpNorm f p μ ≤ R) :
    ∃ u ∈ Metric.closedBall (0 : Lp ℝ p μ) R.toReal, u =ᵐ[μ] fun x ↦ (f x).toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hft := ne_top_of_le_ne_top hR hf
  refine ⟨(memLp_toReal hp0 hft).toLp _, ?_, (memLp_toReal hp0 hft).coeFn_toLp⟩
  rw [mem_closedBall_zero_iff, Lp.norm_toLp,
    eLpNorm_toReal (TauCeti.ae_lt_top_of_eLpNorm_ne_top hp0 hft)]
  exact ENNReal.toReal_mono hR hf

end MeasureTheory.Lp
