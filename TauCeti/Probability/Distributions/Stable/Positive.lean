/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Analysis.Bochner.CharFun.Inversion
public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
public import TauCeti.MeasureTheory.Measure.Dirac
public import TauCeti.Probability.Distributions.Stable.Basic
import TauCeti.Analysis.CompletelyMonotone.Bernstein.LevyKhintchine.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Sector
import TauCeti.Probability.Distributions.Stable.Laplace
import TauCeti.Probability.Distributions.Stable.PDF
import TauCeti.Probability.Distributions.Stable.Support

/-!
# The positive stable laws

For `0 < α < 1` and `c ≥ 0`, the *positive `α`-stable law* with parameter `c` is the law on
`[0, ∞)` with Laplace transform `λ ↦ exp (-c λ ^ α)`. It is the law at time `c` of the
`α`-stable subordinator, and the limit law of normalized sums of independent nonnegative random
variables with regularly varying tails of index `-α`.

In Nolan's `S₀` parameterization it is the totally skewed law `S₀(α, 1, s, m)` with scale
`s = (c cos (π α / 2)) ^ (1 / α)` and location `m = s tan (π α / 2)`, whose `S₁` location is `0`.
This is the counterpart below shape one of the spectrally positive law of
`TauCeti.Probability.Distributions.Stable.SpectrallyPositive`, which has `1 < α ≤ 2`.

## Main definitions

* `TauCeti.Probability.positiveStableScale α c`: the scale `(c cos (π α / 2)) ^ (1 / α)`.
* `TauCeti.Probability.positiveStableMeasure α c`: the positive `α`-stable law.

## Main results

* `TauCeti.Probability.integral_exp_neg_mul_positiveStableMeasure`: the Laplace transform
  `exp (-c λ ^ α)`.
* `TauCeti.Probability.laplaceTransform_map_toNNReal_positiveStableMeasure`: the same transform for
  the law regarded as a measure on `ℝ≥0`.
* `TauCeti.Probability.support_positiveStableMeasure`: for `c > 0` the support is `[0, ∞)`.
* `TauCeti.Probability.ae_nonneg_positiveStableMeasure`: the law is carried by `[0, ∞)`, and for
  `c > 0` by `(0, ∞)` (`TauCeti.Probability.ae_pos_positiveStableMeasure`).
* `TauCeti.Probability.positiveStableMeasure_eq_withDensity`: for `c > 0` the law has a density,
  its Fourier inversion density. In particular it has no atoms
  (`TauCeti.Probability.positiveStableMeasure_singleton`) and is not a point mass
  (`TauCeti.Probability.not_isDegenerate_positiveStableMeasure`).

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications*, volume II,
  second edition, Wiley, 1971, §XIII.6.
* J. P. Nolan, *Univariate Stable Distributions: Models for Heavy Tailed Data*, Springer, 2020,
  chapter 1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal

namespace TauCeti.Probability

variable {α c : ℝ}

/-- The scale `(c cos (π α / 2)) ^ (1 / α)` of the positive `α`-stable law with Laplace transform
`exp (-c λ ^ α)`, in Nolan's `S₀` parameterization. It is meant for `0 < α < 1` and `c ≥ 0`. -/
def positiveStableScale (α c : ℝ) : ℝ≥0 :=
  ((c * cos (π * α / 2)) ^ α⁻¹).toNNReal

/-- The **positive `α`-stable law** with parameter `c`, for `0 < α < 1` and `c ≥ 0`: the law on
`[0, ∞)` with Laplace transform `exp (-c λ ^ α)`. -/
def positiveStableMeasure (α c : ℝ) : Measure ℝ :=
  stableMeasure α 1 (positiveStableScale α c) (positiveStableScale α c * tan (π * α / 2))

/-- The defining formula for the scale of the positive stable law. -/
theorem positiveStableScale_def (α c : ℝ) :
    positiveStableScale α c = ((c * cos (π * α / 2)) ^ α⁻¹).toNNReal := (rfl)

/-- The positive stable law in Nolan's `S₀` parameterization. -/
theorem positiveStableMeasure_def (α c : ℝ) :
    positiveStableMeasure α c =
      stableMeasure α 1 (positiveStableScale α c) (positiveStableScale α c * tan (π * α / 2)) :=
  (rfl)

/-- The `α`-th power of the scale of the positive stable law is `c cos (π α / 2)`. -/
theorem positiveStableScale_rpow (hα : α ∈ Ioo 0 1) (hc : 0 ≤ c) :
    (positiveStableScale α c : ℝ) ^ α = c * cos (π * α / 2) := by
  have h : 0 ≤ c * cos (π * α / 2) :=
    mul_nonneg hc (mul_comm π α ▸ cos_mul_pi_div_two_pos hα.1.le hα.2).le
  rw [positiveStableScale, coe_toNNReal _ (rpow_nonneg h _), rpow_inv_rpow h hα.1.ne']

/-- The scale of the positive stable law is positive for `c > 0`. -/
theorem positiveStableScale_pos (hα : α ∈ Ioo 0 1) (hc : 0 < c) : 0 < positiveStableScale α c :=
  toNNReal_pos.2 (rpow_pos_of_pos
    (mul_pos hc (mul_comm π α ▸ cos_mul_pi_div_two_pos hα.1.le hα.2)) _)

/-- The positive stable laws are probability measures. -/
theorem isProbabilityMeasure_positiveStableMeasure (hα : α ∈ Ioo 0 1) (c : ℝ) :
    IsProbabilityMeasure (positiveStableMeasure α c) :=
  isProbabilityMeasure_stableMeasure ⟨hα.1, by linarith [hα.2]⟩ (by simp) _ _

instance (α c : ℝ) : IsFiniteMeasure (positiveStableMeasure α c) := by
  rw [positiveStableMeasure_def]
  infer_instance

/-- The positive stable law has `S₁` location `0`. -/
private theorem stableS1Location_positiveStable (hα : α ≠ 1) (c : ℝ) :
    stableS1Location α 1 (positiveStableScale α c)
      (positiveStableScale α c * tan (π * α / 2)) = 0 := by
  rw [stableS1Location_of_ne_one hα, one_mul, sub_self]

/-- **The Laplace transform of the positive stable law** is `λ ↦ exp (-c λ ^ α)`. -/
theorem integral_exp_neg_mul_positiveStableMeasure (hα : α ∈ Ioo 0 1) (hc : 0 ≤ c) {l : ℝ}
    (hl : 0 ≤ l) : ∫ x, exp (-(l * x)) ∂positiveStableMeasure α c = exp (-(c * l ^ α)) := by
  have hcos : cos (π * α / 2) ≠ 0 :=
    (mul_comm π α ▸ cos_mul_pi_div_two_pos hα.1.le hα.2 : 0 < cos (π * α / 2)).ne'
  have hscale : (positiveStableScale α c * |(-l)|) ^ α / cos (π * α / 2) = c * l ^ α := by
    rw [abs_neg, abs_of_nonneg hl, mul_rpow (NNReal.coe_nonneg _) hl,
      positiveStableScale_rpow hα hc]
    field_simp
  calc ∫ x, exp (-(l * x)) ∂positiveStableMeasure α c
      = mgf id (positiveStableMeasure α c) (-l) := by simp only [mgf, id_eq, neg_mul]
    _ = exp (-(c * l ^ α)) := by
      rw [positiveStableMeasure_def, mgf_id_stableMeasure_of_ne_one
        ⟨hα.1, by linarith [hα.2]⟩ hα.2.ne (by simp) _ _ (by linarith),
        stableS1Location_positiveStable hα.2.ne, hscale, zero_mul, zero_sub]

/-- For `c > 0` the positive stable law has topological support `[0, ∞)`. -/
@[simp]
theorem support_positiveStableMeasure (hα : α ∈ Ioo 0 1) (hc : 0 < c) :
    (positiveStableMeasure α c).support = Ici 0 := by
  rw [positiveStableMeasure_def, support_stableMeasure_one_of_lt_one hα
    (positiveStableScale_pos hα hc), stableS1Location_positiveStable hα.2.ne]

/-- At `c = 0` the positive stable law is the point mass at `0`. -/
@[simp]
theorem positiveStableMeasure_zero_right (hα : α ∈ Ioo 0 1) :
    positiveStableMeasure α 0 = Measure.dirac 0 := by
  have hs : positiveStableScale α 0 = 0 := by
    simp [positiveStableScale_def, zero_rpow (inv_ne_zero hα.1.ne')]
  rw [positiveStableMeasure_def, hs, stableMeasure_zero_scale ⟨hα.1, by linarith [hα.2]⟩ (by simp)]
  simp

/-- The positive stable law is carried by `[0, ∞)`. -/
theorem ae_nonneg_positiveStableMeasure (hα : α ∈ Ioo 0 1) (hc : 0 ≤ c) :
    ∀ᵐ x ∂positiveStableMeasure α c, 0 ≤ x := by
  rcases hc.eq_or_lt with rfl | hc
  · simp [positiveStableMeasure_zero_right hα, ae_dirac_eq]
  · filter_upwards [(positiveStableMeasure α c).support_mem_ae] with x hx
    rwa [support_positiveStableMeasure hα hc] at hx

/-- **The positive stable laws have a density.** For `c > 0` the positive stable law is Lebesgue
measure weighted by its Fourier inversion density. -/
theorem positiveStableMeasure_eq_withDensity (hα : α ∈ Ioo 0 1) (hc : 0 < c) :
    positiveStableMeasure α c =
      volume.withDensity fun x ↦ ENNReal.ofReal ((positiveStableMeasure α c).charFunDensity x) := by
  rw [positiveStableMeasure_def]
  exact Measure.eq_withDensity_charFunDensity
    (integrable_charFun_stableMeasure α 1 (positiveStableScale_pos hα hc) _)

/-- For `c > 0` the positive stable law gives every singleton zero mass. -/
@[simp]
theorem positiveStableMeasure_singleton (hα : α ∈ Ioo 0 1) (hc : 0 < c) (x : ℝ) :
    positiveStableMeasure α c {x} = 0 := by
  rw [positiveStableMeasure_def]
  exact stableMeasure_singleton (positiveStableScale_pos hα hc) x

/-- For `c > 0` the positive stable law is not a point mass. -/
theorem not_isDegenerate_positiveStableMeasure (hα : α ∈ Ioo 0 1) (hc : 0 < c) :
    ¬ IsDegenerate (positiveStableMeasure α c) := by
  rw [positiveStableMeasure_def]
  exact not_isDegenerate_stableMeasure (positiveStableScale_pos hα hc) _

/-- For `c > 0` the positive stable law is carried by `(0, ∞)`. -/
theorem ae_pos_positiveStableMeasure (hα : α ∈ Ioo 0 1) (hc : 0 < c) :
    ∀ᵐ x ∂positiveStableMeasure α c, 0 < x := by
  filter_upwards [ae_nonneg_positiveStableMeasure hα hc.le,
    measure_eq_zero_iff_ae_notMem.1 (positiveStableMeasure_singleton hα hc 0)] with x hx hx0
  exact hx.lt_of_ne' hx0

/-- **The Laplace transform of the positive stable law on `ℝ≥0`.** Regarded as a measure on `ℝ≥0`,
the positive stable law has Laplace transform `λ ↦ exp (-c λ ^ α)`. -/
theorem laplaceTransform_map_toNNReal_positiveStableMeasure (hα : α ∈ Ioo 0 1) (hc : 0 ≤ c) {l : ℝ}
    (hl : 0 ≤ l) :
    laplaceTransform ((positiveStableMeasure α c).map toNNReal) l = exp (-(c * l ^ α)) := by
  rw [laplaceTransform_apply, integral_map_toNNReal_of_ae_nonneg
    (ae_nonneg_positiveStableMeasure hα hc) (fun x ↦ exp (-(l * x))),
    integral_exp_neg_mul_positiveStableMeasure hα hc hl]

end TauCeti.Probability
