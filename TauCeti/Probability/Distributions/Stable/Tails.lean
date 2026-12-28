/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Stable.LevyMeasure.Basic
import TauCeti.Topology.Algebra.Order.Ring

/-!
# Tail constants of stable Lévy measures

The Lévy intensity used to construct a non-Gaussian scalar stable law has exact power-law
tails. This file records the corresponding real-valued identities and their asymptotic form.
They isolate the constants that enter the one-big-jump analysis of stable-law tails.

For shape `α` and skewness `β`, multiplication of the right and left tail masses by `x ^ α`
gives respectively

`Gamma α * sin (π * α / 2) / π * (1 + β)`

and

`Gamma α * sin (π * α / 2) / π * (1 - β)`.

The constant `Gamma α * sin (π * α / 2) / π` is `TauCeti.Probability.stableTailConstant α`. It is
`1 / π` for `α = 1` and `1 / √(2 π)` for `α = 1 / 2`
(`TauCeti.Probability.stableTailConstant_one`, `TauCeti.Probability.stableTailConstant_one_half`).

These constants determine the range of the skewness: if `x ^ α P(A x)` and `x ^ α P(B x)` tend to
`stableTailConstant α * s ^ α * (1 + β)` and `stableTailConstant α * s ^ α * (1 - β)`, with `s > 0`,
then `|β| ≤ 1` (`TauCeti.Probability.abs_le_one_of_tendsto_tails`; for `α = 1`, with the limits
`s * (1 + β) / π` and `s * (1 - β) / π`, `TauCeti.Probability.abs_le_one_of_tendsto_tails_one`).

## References

* J. P. Nolan, *Univariate Stable Distributions: Models for Heavy Tailed Data*, Springer,
  2020, Chapter 1.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {α β : ℝ}

/-- The universal power-law tail constant for a scalar stable law of shape `α`. -/
def stableTailConstant (α : ℝ) : ℝ :=
  Gamma α * sin (π * α / 2) / π

/-- The stable tail constant in terms of the Gamma and sine functions. -/
theorem stableTailConstant_def (α : ℝ) :
    stableTailConstant α = Gamma α * sin (π * α / 2) / π := (rfl)

/-- The stable tail constant at shape one half, the shape of the Lévy laws, is `1 / √(2 π)`. -/
@[simp]
theorem stableTailConstant_one_half : stableTailConstant 2⁻¹ = (√(2 * π))⁻¹ := by
  rw [stableTailConstant, ← one_div, Gamma_one_half_eq,
    show π * (1 / 2) / 2 = π / 4 by ring, sin_pi_div_four, sqrt_mul zero_le_two]
  field_simp
  rw [sq_sqrt zero_le_two, sq_sqrt pi_pos.le, mul_comm]

/-- At the Gaussian shape the stable tail constant vanishes. -/
@[simp]
theorem stableTailConstant_two : stableTailConstant 2 = 0 := by
  simp [stableTailConstant_def]

/-- The stable tail constant is positive throughout the non-Gaussian shape range. -/
theorem stableTailConstant_pos (hα : α ∈ Ioo 0 2) : 0 < stableTailConstant α := by
  rw [stableTailConstant]
  apply div_pos (mul_pos (Gamma_pos_of_pos hα.1) ?_) pi_pos
  apply sin_pos_of_pos_of_lt_pi
  · exact div_pos (mul_pos pi_pos hα.1) (by norm_num)
  · nlinarith [pi_pos, hα.2]

/-- The stable tail constant of shape `1` is `1 / π`. -/
@[simp]
theorem stableTailConstant_one : stableTailConstant 1 = π⁻¹ := by
  simp [stableTailConstant_def]

/-- If `x ^ α P(A x) → C_α s ^ α (1 + β)` and `x ^ α P(B x) → C_α s ^ α (1 - β)` as `x → ∞`, where
`0 < α < 2`, `s > 0` and `C_α = stableTailConstant α`, then `|β| ≤ 1`. In the applications `A x` and
`B x` are the events `x < Y` and `Y < -x` for a random variable `Y`. -/
theorem abs_le_one_of_tendsto_tails {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A B : ℝ → Set Ω} {s : ℝ≥0} (hα : α ∈ Ioo 0 2) (hs : 0 < s)
    (hright : Tendsto (fun x : ℝ ↦ x ^ α * P.real (A x)) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 + β))))
    (hleft : Tendsto (fun x : ℝ ↦ x ^ α * P.real (B x)) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 - β)))) : |β| ≤ 1 := by
  have hnonneg (A : ℝ → Set Ω) : ∀ᶠ x : ℝ in atTop, 0 ≤ x ^ α * P.real (A x) := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    positivity
  exact abs_le_one_of_tendsto_mul_one_add_of_tendsto_mul_one_sub
    (mul_pos (stableTailConstant_pos hα) (rpow_pos_of_pos (NNReal.coe_pos.2 hs) α))
    (hnonneg A) (hnonneg B) hright hleft

/-- If `x P(A x) → s (1 + β) / π` and `x P(B x) → s (1 - β) / π` as `x → ∞`, where `s > 0`, then
`|β| ≤ 1`. This is `TauCeti.Probability.abs_le_one_of_tendsto_tails` at index one, where
`stableTailConstant 1 = 1 / π`. -/
theorem abs_le_one_of_tendsto_tails_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A B : ℝ → Set Ω} {s : ℝ≥0} (hs : 0 < s)
    (hright : Tendsto (fun x : ℝ ↦ x * P.real (A x)) atTop (𝓝 (s * (1 + β) / π)))
    (hleft : Tendsto (fun x : ℝ ↦ x * P.real (B x)) atTop (𝓝 (s * (1 - β) / π))) : |β| ≤ 1 := by
  refine abs_le_one_of_tendsto_tails (α := 1) (P := P) (A := A) (B := B)
    ⟨one_pos, one_lt_two⟩ hs ?_ ?_
  · simpa only [rpow_one, stableTailConstant_one, inv_mul_eq_div, div_mul_eq_mul_div] using hright
  · simpa only [rpow_one, stableTailConstant_one, inv_mul_eq_div, div_mul_eq_mul_div] using hleft

/-- The normalized right-tail mass of a stable Lévy measure is constant. -/
theorem rpow_mul_toReal_stableLevyMeasure_Ioi (hα : α ∈ Ioo 0 2) (hβ : |β| ≤ 1)
    {x : ℝ} (hx : 0 < x) :
    x ^ α * (stableLevyMeasure α β (Ioi x)).toReal =
      stableTailConstant α * (1 + β) := by
  rw [stableTailConstant]
  rw [stableLevyMeasure_Ioi hα hβ hx]
  rw [ENNReal.toReal_ofReal]
  · rw [add_comm 1 α, Gamma_add_one hα.1.ne']
    field_simp [hα.1.ne', (rpow_pos_of_pos hx α).ne']
  · exact div_nonneg
      (mul_nonneg (stableLevyDensity_coefficient_pos hα).le
        (by linarith [(abs_le.mp hβ).1]))
      (mul_nonneg hα.1.le (rpow_nonneg hx.le α))

/-- The normalized left-tail mass of a stable Lévy measure is constant. -/
theorem rpow_mul_toReal_stableLevyMeasure_Iio (hα : α ∈ Ioo 0 2) (hβ : |β| ≤ 1)
    {x : ℝ} (hx : 0 < x) :
    x ^ α * (stableLevyMeasure α β (Iio (-x))).toReal =
      stableTailConstant α * (1 - β) := by
  rw [stableTailConstant]
  rw [stableLevyMeasure_Iio hα hβ hx]
  rw [ENNReal.toReal_ofReal]
  · rw [add_comm 1 α, Gamma_add_one hα.1.ne']
    field_simp [hα.1.ne', (rpow_pos_of_pos hx α).ne']
  · exact div_nonneg
      (mul_nonneg (stableLevyDensity_coefficient_pos hα).le
        (by linarith [(abs_le.mp hβ).2]))
      (mul_nonneg hα.1.le (rpow_nonneg hx.le α))

/-- The right tail of a stable Lévy measure is a power law. -/
theorem measureReal_stableLevyMeasure_Ioi (hα : α ∈ Ioo 0 2) (hβ : |β| ≤ 1) {x : ℝ}
    (hx : 0 < x) :
    (stableLevyMeasure α β).real (Ioi x) = stableTailConstant α * (1 + β) * x ^ (-α) := by
  rw [measureReal_def, ← rpow_mul_toReal_stableLevyMeasure_Ioi hα hβ hx, rpow_neg hx.le]
  field_simp

/-- The left tail of a stable Lévy measure is a power law. -/
theorem measureReal_stableLevyMeasure_Iio (hα : α ∈ Ioo 0 2) (hβ : |β| ≤ 1) {x : ℝ}
    (hx : 0 < x) :
    (stableLevyMeasure α β).real (Iio (-x)) = stableTailConstant α * (1 - β) * x ^ (-α) := by
  rw [measureReal_def, ← rpow_mul_toReal_stableLevyMeasure_Iio hα hβ hx, rpow_neg hx.le]
  field_simp

/-- The right tail of a stable Lévy measure has its stable power-law constant at infinity. -/
theorem tendsto_rpow_mul_toReal_stableLevyMeasure_Ioi (hα : α ∈ Ioo 0 2)
    (hβ : |β| ≤ 1) :
    Tendsto (fun x : ℝ ↦ x ^ α * (stableLevyMeasure α β (Ioi x)).toReal) atTop
      (nhds (stableTailConstant α * (1 + β))) := by
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_gt_atTop 0] with x hx
  exact rpow_mul_toReal_stableLevyMeasure_Ioi hα hβ hx

/-- The left tail of a stable Lévy measure has its stable power-law constant at infinity. -/
theorem tendsto_rpow_mul_toReal_stableLevyMeasure_Iio (hα : α ∈ Ioo 0 2)
    (hβ : |β| ≤ 1) :
    Tendsto (fun x : ℝ ↦ x ^ α * (stableLevyMeasure α β (Iio (-x))).toReal) atTop
      (nhds (stableTailConstant α * (1 - β))) := by
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_gt_atTop 0] with x hx
  exact rpow_mul_toReal_stableLevyMeasure_Iio hα hβ hx

end TauCeti.Probability
