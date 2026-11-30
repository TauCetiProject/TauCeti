/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Lebesgue integrals of cut-off functions

Multiplying a function `u` by a scalar cutoff `χ` with `‖χ‖ ≤ 1` that vanishes almost everywhere
outside a set `s` does not increase the Lebesgue integral of its extended norm beyond that of `u`
over `s`.

Neither the cutoff nor `u` need be measurable. For a nonmeasurable function the Lebesgue integral
`∫⁻` of its extended norm is the lower integral (the supremum over measurable minorants), so the
statement is about these lower integrals. For an a.e.-strongly measurable `f`, `∫⁻ ‖f‖ₑ` is the
`L¹` seminorm `eLpNorm f 1 μ`.

## Main statements

* `TauCeti.lintegral_enorm_smul_le_setLIntegral`: `∫⁻ ‖χ • u‖ₑ ≤ ∫⁻_s ‖u‖ₑ`.
-/

public section

namespace TauCeti

open MeasureTheory Set

variable {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}

/-- Multiplying by a cutoff `χ` with `‖χ‖ ≤ 1` almost everywhere that vanishes almost everywhere
outside `s` does not increase the Lebesgue integral of the extended norm beyond that over `s`:
`∫⁻ ‖χ • u‖ₑ ≤ ∫⁻_s ‖u‖ₑ`. Neither `s` nor the functions need be measurable; for nonmeasurable
functions both sides are lower integrals. -/
theorem lintegral_enorm_smul_le_setLIntegral [SeminormedAddGroup 𝕜]
    [SeminormedAddGroup E] [SMulZeroClass 𝕜 E] [IsBoundedSMul 𝕜 E] {χ : α → 𝕜}
    (hχ1 : ∀ᵐ x ∂μ, ‖χ x‖ ≤ 1) (hχs : ∀ᵐ x ∂μ, x ∉ s → χ x = 0) (u : α → E) :
    ∫⁻ x, ‖χ x • u x‖ₑ ∂μ ≤ ∫⁻ x in s, ‖u x‖ₑ ∂μ := by
  refine (lintegral_mono_ae ((hχ1.and hχs).mono fun x hx => eNorm_smul_le.trans ?_)).trans
    (lintegral_indicator_le _ s)
  by_cases hxs : x ∈ s
  · rw [indicator_of_mem hxs]
    exact mul_le_of_le_one_left' (by simpa [← ofReal_norm] using hx.1)
  · simp [hx.2 hxs, ← ofReal_norm]

end TauCeti
