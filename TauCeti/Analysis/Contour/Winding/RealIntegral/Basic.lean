/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Analysis.Contour.Winding.Integrand
public import TauCeti.Analysis.Contour.Winding.Number.Basic
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Basic
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.EndpointRatio
import TauCeti.Analysis.Contour.Winding.PrincipalValueRealIntegral

/-!
# The real formula for the winding number

For a closed piecewise-`C¹` curve `γ` that avoids a point `w`, Hungerbühler–Wasem Prop 2.3
evaluates the generalized winding number by the **real** integral

`n_w(γ) = (1 / 2π) ∫_a^b (x ẏ − y ẋ) / (x² + y²) dt`,

where `x + i y = γ − w`. This file extends that off-curve case to absolutely continuous curves,
closed or not. Writing `γ − w = x + i y` and `γ' = ẋ + i ẏ`, the winding integrand
`(γ − w)⁻¹ · γ'` has imaginary part exactly `(x ẏ − y ẋ) / (x² + y²)` (the real integrand above,
here with denominator `Complex.normSq (γ − w) = x² + y²`); this pointwise piece is
`realWindingIntegrand_eq_div`. For a curve that avoids `w`, the real part of the winding number is
therefore the real integral above, the angle swept by `γ − w` divided by `2π`, and its imaginary
part is `(log ‖γ a − w‖ − log ‖γ b − w‖) / 2π`
(`AbsolutelyContinuousOnInterval.im_windingNumber`), which vanishes when the endpoints are
equidistant from `w`, in particular for a closed curve. This is the off-curve (no
principal-value) case of the real formula; the on-curve bounded-integrand form and the
`½·k·|Λ̇|` crossing value need the immersion geometry and stay separate.

## Main results

* `AbsolutelyContinuousOnInterval.re_windingNumber_eq_real_integral` — the real part of the winding
  number of an absolutely continuous curve off `w` is the real integral
  `(1 / 2π) ∫ (x ẏ − y ẋ) / (x² + y²)`.
* `AbsolutelyContinuousOnInterval.windingNumber_eq_real_integral` — the winding number itself is
  that real integral when the endpoints of the curve are equidistant from `w`, for instance when the
  curve is closed.

## References

* N. Hungerbühler, M. Wasem, *Non-integer valued winding numbers and a generalized Residue
  Theorem*, arXiv:1808.00997 — Prop 2.3.

## Provenance

The pointwise imaginary-part decomposition and the real winding formula are migrated and cleaned
from the AINTLIB `LeanModularForms` generalized-winding-number development, restated here for a raw
`γ : ℝ → ℂ` on an oriented interval.
-/

public section

open Complex MeasureTheory Set intervalIntegral

open scoped Interval

namespace TauCeti.Contour

/-- **The real part of the winding number as a real integral.** For an absolutely continuous curve
`γ` on the oriented interval with endpoints `a`, `b` that avoids `w`, closed or not, the real part
of the winding number about `w` is the real integral

`Re n_w(γ) = (1 / 2π) ∫_a^b (x ẏ − y ẋ) / (x² + y²) dt`,   `x + i y = γ − w`,

the angle swept by `γ − w`, divided by `2π`. -/
theorem _root_.AbsolutelyContinuousOnInterval.re_windingNumber_eq_real_integral {γ : ℝ → ℂ}
    {w : ℂ} {a b : ℝ} (hγ : AbsolutelyContinuousOnInterval γ a b) (hw : w ∉ γ '' Set.uIcc a b) :
    (windingNumber γ a b w).re
      = 1 / (2 * Real.pi) * ∫ t in a..b, realWindingIntegrand (γ t - w) (deriv γ t) := by
  have h_int := hγ.intervalIntegrable_inv_sub_mul_deriv hw
  -- The real integrand is the imaginary part of the index integrand.
  have hreal : (fun t ↦ realWindingIntegrand (γ t - w) (deriv γ t)) =
      fun t ↦ ((γ t - w)⁻¹ * deriv γ t).im := funext fun t ↦ realWindingIntegrand_def _ _
  refine windingNumber_re_eq_real_integral
    (cauchyPVExistsAt_of_avoidance hγ.continuousOn (fun t ht h ↦ hw ⟨t, ht, h⟩) h_int) ?_
  rw [hreal]
  exact ⟨h_int.1.im, h_int.2.im⟩

/-- **The real formula for the winding number**, an absolutely continuous extension of the off-curve
case of Hungerbühler–Wasem Prop 2.3. For an absolutely continuous curve `γ` on the oriented interval
with endpoints `a`, `b` that avoids `w`, and whose endpoints are equidistant from `w`, for instance
a closed curve, the generalized winding number about `w` is the real integral

`n_w(γ) = (1 / 2π) ∫_a^b (x ẏ − y ẋ) / (x² + y²) dt`,   `x + i y = γ − w`,

with no principal value. -/
theorem _root_.AbsolutelyContinuousOnInterval.windingNumber_eq_real_integral {γ : ℝ → ℂ} {w : ℂ}
    {a b : ℝ} (hγ : AbsolutelyContinuousOnInterval γ a b) (hγw : ‖γ a - w‖ = ‖γ b - w‖)
    (hw : w ∉ γ '' Set.uIcc a b) :
    windingNumber γ a b w
      = ((1 / (2 * Real.pi)
          * ∫ t in a..b, realWindingIntegrand (γ t - w) (deriv γ t) : ℝ) : ℂ) := by
  -- The real part is the real integral for every curve avoiding `w`, and the imaginary part
  -- `(log ‖γ a − w‖ − log ‖γ b − w‖) / 2π` vanishes for equidistant endpoints.
  apply Complex.ext
  · rw [hγ.re_windingNumber_eq_real_integral hw, Complex.ofReal_re]
  · rw [hγ.im_windingNumber hw, hγw, sub_self, zero_div, Complex.ofReal_im]

end TauCeti.Contour
