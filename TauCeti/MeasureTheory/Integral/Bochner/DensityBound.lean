/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integrals of functions dominated by an affine function of a density

If `‖f‖ ≤ A (ρ + 1)` on a measurable set `D` of finite measure, for a constant `A ≥ 0` and a
density `ρ` whose lower integral over a larger set is at most `E₀`, then
`‖∫_D f‖ ≤ A (max E₀ 0 + μ D)`. Neither `f` nor `ρ` needs to be measurable or integrable: the bound
passes through lower integrals. This is the form in which an energy bound controls the integral of a
quantity that is pointwise at most the energy density plus a constant.

## Main results

* `TauCeti.norm_setIntegral_le_mul_add_measureReal_of_norm_le_mul_add_one`: the bound
  `A (max E₀ 0 + μ D)`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- **Integrals dominated by an affine function of a density.** If `‖f‖ ≤ A (ρ + 1)` on a
measurable set `D` of finite measure, with `A ≥ 0`, and the lower integral of `ρ` over a set
containing `D` is at most `E₀`, then `‖∫_D f‖ ≤ A (max E₀ 0 + μ D)`. No measurability of `f` or `ρ`
is needed. -/
theorem norm_setIntegral_le_mul_add_measureReal_of_norm_le_mul_add_one {α G : Type*}
    [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : α → G}
    {ρ : α → ℝ} {D S : Set α} {A E₀ : ℝ} (hD : MeasurableSet D) (hDv : μ D ≠ ∞) (hDS : D ⊆ S)
    (hA : 0 ≤ A) (hf : ∀ z ∈ D, ‖f z‖ ≤ A * (ρ z + 1))
    (hE : ∫⁻ z in S, ENNReal.ofReal (ρ z) ∂μ ≤ ENNReal.ofReal E₀) :
    ‖∫ z in D, f z ∂μ‖ ≤ A * (max E₀ 0 + μ.real D) := by
  have h : ‖∫ z in D, f z ∂μ‖ₑ ≤ ENNReal.ofReal (A * (max E₀ 0 + μ.real D)) :=
    calc ‖∫ z in D, f z ∂μ‖ₑ ≤ ∫⁻ z in D, ‖f z‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ z in D, ENNReal.ofReal A * (ENNReal.ofReal (ρ z) + 1) ∂μ := by
          refine setLIntegral_mono' hD fun z hz ↦ ?_
          rw [← ofReal_norm, ← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_le_ofReal (hf z hz)).trans
            ((ENNReal.ofReal_mul hA).trans_le (by gcongr; exact ENNReal.ofReal_add_le))
      _ = ENNReal.ofReal A * ((∫⁻ z in D, ENNReal.ofReal (ρ z) ∂μ) + μ D) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_right _ measurable_const, setLIntegral_one]
      _ ≤ ENNReal.ofReal A * (ENNReal.ofReal (max E₀ 0) + ENNReal.ofReal (μ.real D)) := by
          rw [ofReal_measureReal hDv]
          gcongr
          exact (lintegral_mono_set hDS).trans
            (hE.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      _ = _ := by
          rw [← ENNReal.ofReal_add (le_max_right _ _) measureReal_nonneg, ← ENNReal.ofReal_mul hA]
  rw [← ofReal_norm] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

end TauCeti
