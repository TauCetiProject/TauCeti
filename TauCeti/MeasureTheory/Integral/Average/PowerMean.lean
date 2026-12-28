/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Average

/-!
# Power means of nonnegative functions

For a function `u` with values in `[0, ∞]` and a real exponent `p`, the `p`-th power mean of `u`
is `(⨍⁻ x, u x ^ p ∂μ) ^ p⁻¹`. For every exponent it is monotone in `u`
(`TauCeti.laverage_rpow_rpow_inv_mono_ae`). For `p > 0` it increases with the exponent
(`TauCeti.laverage_rpow_rpow_inv_le_of_exponent_le`): this is Jensen's inequality
`TauCeti.rpow_laverage_le_laverage_rpow` for the convex power `t ↦ t ^ (r / p)` applied to `u ^ p`.
No measurability of `u` and no finiteness of the measure is needed; when the measure is zero or
infinite, every average vanishes and both sides are zero. For `p ≥ 1` it is countably subadditive on
almost everywhere measurable functions (`TauCeti.laverage_tsum_rpow_rpow_inv_le`): this is
Minkowski's inequality for the normalized measure.

Comparing normalized moments of different orders in this way is how bounds on mean oscillations
at one exponent pass to smaller exponents.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer GTM 249, 2014, §7.5.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Power means are monotone.** If `u ≤ v` almost everywhere, then for every real exponent `p`
the power mean `(⨍⁻ x, u x ^ p ∂μ) ^ p⁻¹` is at most that of `v`. For a negative exponent both
powers reverse the order, and for `p = 0` both sides are `1`. -/
theorem laverage_rpow_rpow_inv_mono_ae {u v : X → ℝ≥0∞} {p : ℝ} (h : u ≤ᶠ[ae μ] v) :
    (⨍⁻ x, u x ^ p ∂μ) ^ p⁻¹ ≤ (⨍⁻ x, v x ^ p ∂μ) ^ p⁻¹ := by
  rcases lt_trichotomy p 0 with hp | rfl | hp
  · exact ENNReal.rpow_le_rpow_of_nonpos (laverage_mono_ae <| h.mono fun x hx ↦
      ENNReal.rpow_le_rpow_of_nonpos hx hp.le) (inv_lt_zero.2 hp).le
  · simp
  · exact ENNReal.rpow_le_rpow (laverage_mono_ae <| h.mono fun x hx ↦
      ENNReal.rpow_le_rpow hx hp.le) (inv_nonneg.2 hp.le)

/-- **Power means increase with the exponent.** For `0 < p ≤ r`, the `p`-th power mean
`(⨍⁻ x, u x ^ p ∂μ) ^ p⁻¹` of a function with values in `[0, ∞]` is at most its `r`-th power
mean. -/
theorem laverage_rpow_rpow_inv_le_of_exponent_le {u : X → ℝ≥0∞} {p r : ℝ} (hp : 0 < p)
    (hpr : p ≤ r) : (⨍⁻ x, u x ^ p ∂μ) ^ p⁻¹ ≤ (⨍⁻ x, u x ^ r ∂μ) ^ r⁻¹ := by
  have hr : 0 < r := hp.trans_le hpr
  -- Jensen for `t ↦ t ^ (r / p)`: `(⨍ u ^ p) ^ (r / p) ≤ ⨍ (u ^ p) ^ (r / p) = ⨍ u ^ r`.
  have hJ : (⨍⁻ x, u x ^ p ∂μ) ^ (r / p) ≤ ⨍⁻ x, u x ^ r ∂μ := by
    simpa only [← ENNReal.rpow_mul, mul_div_cancel₀ r hp.ne'] using
      rpow_laverage_le_laverage_rpow (μ := μ) (u := fun x ↦ u x ^ p) ((one_le_div hp).2 hpr)
  calc (⨍⁻ x, u x ^ p ∂μ) ^ p⁻¹ = ((⨍⁻ x, u x ^ p ∂μ) ^ (r / p)) ^ r⁻¹ := by
        rw [← ENNReal.rpow_mul]
        congr 1
        field_simp
    _ ≤ (⨍⁻ x, u x ^ r ∂μ) ^ r⁻¹ := ENNReal.rpow_le_rpow hJ (inv_nonneg.2 hr.le)

/-- **Minkowski's inequality for power means.** For `1 ≤ p`, the `p`-th power mean of the sum of a
countable family of almost everywhere measurable functions with values in `[0, ∞]` is at most the
sum of their `p`-th power means. -/
theorem laverage_tsum_rpow_rpow_inv_le {ι : Type*} [Countable ι] {f : ι → X → ℝ≥0∞}
    (hf : ∀ i, AEMeasurable (f i) μ) {p : ℝ} (hp : 1 ≤ p) :
    (⨍⁻ x, (∑' i, f i x) ^ p ∂μ) ^ p⁻¹ ≤ ∑' i, (⨍⁻ x, f i x ^ p ∂μ) ^ p⁻¹ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h {u : X → ℝ≥0∞} (hu : AEMeasurable u μ) :
      (⨍⁻ x, u x ^ p ∂μ) ^ p⁻¹ = eLpNorm u (.ofReal p) ((μ Set.univ)⁻¹ • μ) := by
    simpa only [eNorm_eq_self, ENNReal.toReal_ofReal hp0.le] using
      laverage_rpow_enorm_rpow_inv_eq_eLpNorm_smul_measure (ENNReal.ofReal_pos.2 hp0).ne'
        ENNReal.ofReal_ne_top hu.aestronglyMeasurable
  rw [h (.tsum hf)]
  simp_rw [h (hf _)]
  exact eLpNorm_tsum_le (fun i ↦ (hf i).smul_measure _) (ENNReal.one_le_ofReal.2 hp)

end TauCeti
