/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Negative powers of the symmetric height on the positive reals

The function `H t = max t t⁻¹` on the positive reals is invariant under inversion. For the
multiplicative Haar measure `dt / t` (`TauCeti.multHaar`) the integral of `H ^ (-r)` is `2 / r` for
every `r > 0`, and it diverges for `r ≤ 0`.

This is the model case of a height on a group: `max t t⁻¹` on the multiplicative group `(0, ∞)`
with its Haar measure, where the range of exponents with `H ^ (-r)` integrable can be computed
exactly. In general, for a positive function `H` and `r ≥ 0`, finiteness of the integral of
`H ^ (-r)` bounds the volume of `{H ≤ T}` by a constant times `T ^ r`; see
`TauCeti.measure_le_rpow_mul_lintegral_rpow_neg`.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- The function `max t t⁻¹ ^ (-r)` is invariant under `t ↦ 1 / t`. -/
private theorem max_inv_rpow_neg_one_sq_div (r t : ℝ) :
    max (1 ^ 2 / t) (1 ^ 2 / t)⁻¹ ^ (-r) = max t t⁻¹ ^ (-r) := by
  rw [one_pow, one_div, inv_inv, max_comm]

/-- On `(1, ∞)` the product of `t⁻¹` and `max t t⁻¹ ^ (-r)` is `t ^ (-r - 1)`. -/
private theorem inv_smul_indicator_max_inv_rpow_neg (r : ℝ) :
    (fun t : ℝ ↦ t⁻¹ • (Ioi 1).indicator (fun t ↦ max t t⁻¹ ^ (-r)) t) =
      (Ioi 1).indicator fun t ↦ t ^ (-r - 1) := by
  ext t
  by_cases ht : t ∈ Ioi (1 : ℝ)
  · have h1 : 1 ≤ t := le_of_lt ht
    rw [indicator_of_mem ht, indicator_of_mem ht, max_eq_left ((inv_le_one_of_one_le₀ h1).trans h1),
      Real.rpow_sub_one (zero_lt_one.trans_le h1).ne', smul_eq_mul, inv_mul_eq_div]
  · rw [indicator_of_notMem ht, indicator_of_notMem ht, smul_zero]

/-- The negative powers of `max t t⁻¹` are integrable on the positive reals for `dt / t` exactly
when the exponent is negative. At `r = 0` the integral of `dt / t` diverges. -/
theorem integrable_multHaar_max_inv_rpow_neg_iff {r : ℝ} :
    Integrable (fun t : ℝ ↦ max t t⁻¹ ^ (-r)) multHaar ↔ 0 < r := by
  rw [integrable_multHaar_iff_of_sq_div (a := 1) (ae_of_all _ (max_inv_rpow_neg_one_sq_div r)),
    ← integrable_indicator_iff measurableSet_Ioi, integrable_multHaar_iff,
    inv_smul_indicator_max_inv_rpow_neg, IntegrableOn, integrable_indicator_iff measurableSet_Ioi,
    IntegrableOn, Measure.restrict_restrict_of_subset (Ioi_subset_Ioi zero_le_one),
    ← IntegrableOn, integrableOn_Ioi_rpow_iff zero_lt_one]
  constructor <;> intro h <;> linarith

/-- **The integral of a negative power of the height `max t t⁻¹`** over the positive reals for the
multiplicative Haar measure `dt / t` is `2 / r`, for every `r > 0`. -/
theorem integral_multHaar_max_inv_rpow_neg {r : ℝ} (hr : 0 < r) :
    ∫ t, max t t⁻¹ ^ (-r) ∂multHaar = 2 / r := by
  have h : ∫ t in Ioi (1 : ℝ), max t t⁻¹ ^ (-r) ∂multHaar = 1 / r := by
    rw [← integral_indicator measurableSet_Ioi, integral_multHaar_eq_setIntegral,
      inv_smul_indicator_max_inv_rpow_neg, setIntegral_indicator measurableSet_Ioi,
      inter_eq_self_of_subset_right (Ioi_subset_Ioi zero_le_one),
      integral_Ioi_rpow_of_lt (by linarith) zero_lt_one]
    simp
  rw [integral_multHaar_eq_two_smul_of_sq_div one_pos
    (ae_of_all _ (max_inv_rpow_neg_one_sq_div r)), h]
  ring

end TauCeti
