/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Negative powers of the symmetric height on the positive reals

The function `H t = max t t⁻¹` on the positive reals is invariant under inversion. For the
multiplicative Haar measure `dt / t` the integral of `H ^ (-r)` is `2 / r` for every `r > 0`, and it
diverges for `r ≤ 0`.

This is the model case of a height on a group: `max t t⁻¹` on the multiplicative group `(0, ∞)`
with its Haar measure, where the range of exponents with `H ^ (-r)` integrable can be computed
exactly. In general, for a positive function `H` and `r ≥ 0`, finiteness of the integral of
`H ^ (-r)` bounds the volume of `{H ≤ T}` by a constant times `T ^ r`; see
`TauCeti.measure_le_rpow_mul_lintegral_rpow_neg`.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- On `(0, 1]` the function `max t t⁻¹ ^ (-r) * t⁻¹` is `t ^ (r - 1)`. -/
private theorem max_inv_rpow_neg_mul_inv_of_le_one (r : ℝ) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    max t t⁻¹ ^ (-r) * t⁻¹ = t ^ (r - 1) := by
  rw [max_eq_right (h1.trans ((one_le_inv₀ h0).2 h1)), Real.inv_rpow h0.le, Real.rpow_neg h0.le,
    inv_inv, Real.rpow_sub_one h0.ne', div_eq_mul_inv]

/-- On `[1, ∞)` the function `max t t⁻¹ ^ (-r) * t⁻¹` is `t ^ (-r - 1)`. -/
private theorem max_inv_rpow_neg_mul_inv_of_one_le (r : ℝ) {t : ℝ} (h1 : 1 ≤ t) :
    max t t⁻¹ ^ (-r) * t⁻¹ = t ^ (-r - 1) := by
  rw [max_eq_left ((inv_le_one_of_one_le₀ h1).trans h1),
    Real.rpow_sub_one (zero_lt_one.trans_le h1).ne', div_eq_mul_inv]

/-- The negative powers of `max t t⁻¹` are integrable on the positive reals for `dt / t` exactly
when the exponent is negative. At `r = 0` the integral of `dt / t` diverges. -/
theorem integrableOn_Ioi_max_inv_rpow_neg_mul_inv_iff {r : ℝ} :
    IntegrableOn (fun t : ℝ ↦ max t t⁻¹ ^ (-r) * t⁻¹) (Ioi 0) ↔ 0 < r := by
  have h₂ : IntegrableOn (fun t : ℝ ↦ max t t⁻¹ ^ (-r) * t⁻¹) (Ioi 1) ↔ 0 < r := by
    rw [integrableOn_congr_fun
      (fun t (ht : t ∈ Ioi 1) ↦ max_inv_rpow_neg_mul_inv_of_one_le r (le_of_lt ht))
      measurableSet_Ioi, integrableOn_Ioi_rpow_iff zero_lt_one]
    constructor <;> intro h <;> linarith
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union, h₂, and_iff_right_iff_imp]
  intro hr
  rw [integrableOn_congr_fun
    (fun t (ht : t ∈ Ioc 0 1) ↦ max_inv_rpow_neg_mul_inv_of_le_one r ht.1 ht.2)
    measurableSet_Ioc, ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact intervalIntegral.intervalIntegrable_rpow' (by linarith)

/-- **The integral of a negative power of the height `max t t⁻¹`** over the positive reals for the
multiplicative Haar measure `dt / t` is `2 / r`, for every `r > 0`. -/
theorem integral_Ioi_max_inv_rpow_neg_mul_inv {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), max t t⁻¹ ^ (-r) * t⁻¹ = 2 / r := by
  have hint := integrableOn_Ioi_max_inv_rpow_neg_mul_inv_iff.2 hr
  have h₁ : ∫ t in Ioc (0 : ℝ) 1, max t t⁻¹ ^ (-r) * t⁻¹ = 1 / r := by
    rw [setIntegral_congr_fun measurableSet_Ioc
        (fun t ht ↦ max_inv_rpow_neg_mul_inv_of_le_one r ht.1 ht.2),
      ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (.inl (by linarith))]
    simp [hr.ne']
  have h₂ : ∫ t in Ioi (1 : ℝ), max t t⁻¹ ^ (-r) * t⁻¹ = 1 / r := by
    rw [setIntegral_congr_fun measurableSet_Ioi
        (fun t ht ↦ max_inv_rpow_neg_mul_inv_of_one_le r (le_of_lt ht)),
      integral_Ioi_rpow_of_lt (by linarith) zero_lt_one]
    simp
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one] at hint ⊢
  rw [setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint.left_of_union
    hint.right_of_union, h₁, h₂]
  ring

end TauCeti
