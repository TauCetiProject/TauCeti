/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# A point below the `Lᵖ` mean

The first moment method (`MeasureTheory.exists_notMem_null_le_laverage`) finds a point where a
function is at most its mean. Applied to `‖f‖ₑ ^ p` on a set `s` of finite positive measure, it
gives a point `x ∈ s` with `‖f x‖ₑ ^ p μ(s) ≤ ‖f‖_{Lᵖ(s)} ^ p`, that is, `‖f x‖ₑ` is at most the
`Lᵖ` mean `μ(s)^(-1/p) ‖f‖_{Lᵖ(s)}` of `f` over `s`
(`TauCeti.exists_mem_enorm_rpow_mul_le_eLpNorm_rpow`). This is how a bound on an `Lᵖ` norm over a
set produces a point value, as in Harnack chains for weak Harnack inequalities.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {α ε : Type*} [MeasurableSpace α] {μ : Measure α} [TopologicalSpace ε] [ContinuousENorm ε]

/-- **A point below the `Lᵖ` mean.** Let `p > 0` and let `s` be a null measurable set of finite
positive measure. An almost everywhere strongly measurable function `f` on `s` satisfies
`‖f x‖ₑ ^ p μ(s) ≤ ‖f‖_{Lᵖ(s)} ^ p` at some point `x ∈ s`. -/
theorem exists_mem_enorm_rpow_mul_le_eLpNorm_rpow {f : α → ε} {s : Set α} {p : ℝ} (hp : 0 < p)
    (hs : NullMeasurableSet s μ) (hs0 : μ s ≠ 0) (hsi : μ s ≠ ∞)
    (hf : AEStronglyMeasurable f (μ.restrict s)) :
    ∃ x ∈ s, ‖f x‖ₑ ^ p * μ s ≤ eLpNorm f (ENNReal.ofReal p) (μ.restrict s) ^ p := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hsi
  obtain ⟨x, hx, hle⟩ := exists_notMem_null_le_laverage (N := sᶜ)
    (Measure.restrict_eq_zero.not.2 hs0) (hf.eNorm.pow_const p) (ae_iff.1 (ae_restrict_mem₀ hs))
  have hint := lintegral_rpow_enorm_eq_eLpNorm_rpow (ENNReal.ofReal_pos.2 hp).ne'
    ENNReal.ofReal_ne_top hf
  rw [ENNReal.toReal_ofReal hp.le] at hint
  rw [laverage_eq, Measure.restrict_apply_univ, hint,
    ENNReal.le_div_iff_mul_le (Or.inl hs0) (Or.inl hsi)] at hle
  exact ⟨x, notMem_compl_iff.1 hx, hle⟩

end TauCeti
