/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The radial integral of `1 / (2 (1 - r²))`

The Lebesgue integral of `r / (2 (1 - r²))` over `(0, R]`, `0 ≤ R < 1`, is `-log (1 - R²) / 4`.
The integrand is the density `1 / (2 (1 - |w|²))` of the plane in polar coordinates, which is the
hyperbolic volume lying above the point `w` of the unit disc and outside the unit hemisphere in
the upper half-space model of hyperbolic three-space.

## Main results

* `TauCeti.lintegral_Ioc_ofReal_mul_inv_one_sub_sq_div_two`: the value of the integral.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- The radial integral `∫₀^R r / (2 (1 - r²)) dr = -log (1 - R²) / 4`, for `0 ≤ R < 1`. -/
theorem lintegral_Ioc_ofReal_mul_inv_one_sub_sq_div_two {R : ℝ} (hR : 0 ≤ R)
    (hR₁ : R < 1) :
    ∫⁻ r in Ioc 0 R, ENNReal.ofReal (r * ((1 - r ^ 2)⁻¹ / 2)) =
      ENNReal.ofReal (-Real.log (1 - R ^ 2) / 4) := by
  have hpos : ∀ r ∈ Icc 0 R, 0 < 1 - r ^ 2 := fun r hr ↦ by nlinarith [hr.1, hr.2]
  have hderiv : ∀ r ∈ uIcc 0 R,
      HasDerivAt (fun r : ℝ ↦ -Real.log (1 - r ^ 2) / 4) (r * ((1 - r ^ 2)⁻¹ / 2)) r := by
    intro r hr
    rw [uIcc_of_le hR] at hr
    convert (((hasDerivAt_pow 2 r).const_sub 1).log (hpos r hr).ne').neg.div_const 4 using 1
    field_simp
    push_cast
    ring
  have hcont : ContinuousOn (fun r : ℝ ↦ r * ((1 - r ^ 2)⁻¹ / 2)) (Icc 0 R) :=
    continuousOn_id.mul (((continuousOn_const.sub (continuousOn_pow 2)).inv₀
      fun r hr ↦ (hpos r hr).ne').div_const 2)
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr ↦
      mul_nonneg hr.1.le (div_nonneg (inv_nonneg.2 (hpos r (Ioc_subset_Icc_self hr)).le)
        zero_le_two))),
    ← intervalIntegral.integral_of_le hR, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable_of_Icc hR)]
  simp

end TauCeti
