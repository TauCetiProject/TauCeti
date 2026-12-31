/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
import TauCeti.Probability.BrownianMotion.Level.Window

/-!
# Examples for the zeros of Brownian motion in a time window

The probability `(2 / π) arctan √(ε / a)` of a zero in `[a, a + ε]` depends only on the ratio
`ε / a`. It is `1 / 2` on `[a, 2a]`, `2 / 3` on `[a, 4a]` and `1 / 3` on `[a, 4a / 3]`. It is also
`(2 / π) arccos √(a / (a + ε))`, the form in which the arcsine law of the last zero gives it. That
form holds for every `a`, but the formulas with `ε / a` need `a ≠ 0`: a window starting at time `0`
contains a zero almost surely, while the right-hand side is `0` there, by the convention
`ε / 0 = 0`.
-/

public section

open MeasureTheory Real Set ProbabilityTheory
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Brownian motion has a zero in `[a, 2a]` with probability `1 / 2`. -/
example (hB : IsBrownianReal B P) {a : ℝ≥0} (ha : a ≠ 0) :
    P {ω | ∃ t ∈ Icc a (a + a), B t ω = 0} = ENNReal.ofReal (1 / 2) := by
  have ha' : (a : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 ha
  rw [hB.measure_exists_mem_Icc_eq_zero_eq ha, div_self ha', sqrt_one, arctan_one]
  congr 1
  field_simp
  norm_num

/-- Brownian motion has a zero in `[a, 4a]` with probability `2 / 3`. -/
example (hB : IsBrownianReal B P) {a : ℝ≥0} (ha : a ≠ 0) :
    P {ω | ∃ t ∈ Icc a (a + 3 * a), B t ω = 0} = ENNReal.ofReal (2 / 3) := by
  have ha' : (a : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 ha
  rw [hB.measure_exists_mem_Icc_eq_zero_eq ha, NNReal.coe_mul, mul_div_cancel_right₀ _ ha',
    NNReal.coe_ofNat, arctan_sqrt_three]
  congr 1
  field_simp

/-- Brownian motion has a zero in `[a, 4a / 3]` with probability `1 / 3`. -/
example (hB : IsBrownianReal B P) {a : ℝ≥0} (ha : a ≠ 0) :
    P {ω | ∃ t ∈ Icc a (a + 3⁻¹ * a), B t ω = 0} = ENNReal.ofReal (1 / 3) := by
  have ha' : (a : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 ha
  rw [hB.measure_exists_mem_Icc_eq_zero_eq ha, NNReal.coe_mul, mul_div_cancel_right₀ _ ha',
    NNReal.coe_inv, NNReal.coe_ofNat, sqrt_inv, arctan_inv_sqrt_three]
  congr 1
  field_simp
  norm_num

/-- The probability of a zero in `[a, a + ε]`, written with the arccosine. No condition on `a`
is needed: at `a = 0` both sides are `1`. -/
example (hB : IsBrownianReal B P) (a ε : ℝ≥0) :
    P {ω | ∃ t ∈ Icc a (a + ε), B t ω = 0} =
      ENNReal.ofReal (2 / π * arccos √(a / (a + ε))) := by
  rcases eq_or_ne a 0 with rfl | ha
  · have := (hB.hasLaw_eval 0).isProbabilityMeasure
    have h : ∀ᵐ ω ∂P, ∃ t ∈ Icc 0 (0 + ε), B t ω = 0 :=
      hB.eval_zero_ae_eq_zero.mono fun _ h ↦ ⟨0, ⟨le_rfl, zero_le⟩, h⟩
    rw [measure_congr (Filter.eventuallyEqSet_univ.2 h), measure_univ]
    simp
  have h : 1 + (ε : ℝ) / a = ((a : ℝ) / (a + ε))⁻¹ := by field_simp
  rw [hB.measure_exists_mem_Icc_eq_zero_eq ha, arctan_eq_arccos (sqrt_nonneg _),
    sq_sqrt (by positivity), h, sqrt_inv, inv_inv]

/-- A window starting at time `0` contains a zero almost surely, so the hypothesis `a ≠ 0` cannot be
dropped from the formulas with `ε / a`. -/
example (hB : IsBrownianReal B P) (ε : ℝ≥0) :
    ∀ᵐ ω ∂P, ∃ t ∈ Icc 0 (0 + ε), B t ω = 0 :=
  hB.eval_zero_ae_eq_zero.mono fun _ h ↦ ⟨0, ⟨le_rfl, zero_le⟩, h⟩
