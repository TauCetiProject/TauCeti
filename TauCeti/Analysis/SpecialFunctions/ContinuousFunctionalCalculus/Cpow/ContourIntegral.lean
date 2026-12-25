/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Cpow.Basic
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Cpow.IntegralRepresentation
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ContourIntegral

/-!
# Seeley's contour integral for the complex powers between `0` and `1`

Let `b` be a nonnegative element of a C⋆-algebra, and think of `b` as the inverse of a positive
operator `A = b⁻¹`. The complex powers `b ^ z = cfc (· ^ z) b` with `0 < Re z < 1`, with the
principal branch, are Seeley's complex powers `A ^ (-z)`, and for every `r ≥ 0` such that `1 - λ b`
is invertible for `|λ| ≤ r`, `b ^ z` is

`(sin (π z) / π) ∫_r^∞ t ^ (-z) b (1 + t b)⁻¹ dt - (i / 2π) ∮_{|λ| = r} λ ^ (-z) b (1 - λ b)⁻¹ dλ`

(`CFC.cfc_cpow_eq_integral_Ioi_sub_circleIntegral`). This is the contour integral
`(i / 2π) ∫_Γ λ ^ (-z) (A - λ)⁻¹ dλ` of `CFC.rpow_eq_integral_Ioi_sub_circleIntegral` for complex
exponents, the deformation (`TauCeti.smul_integral_Ioi_eq_smul_integral_Ioi_sub_circleIntegral`)
of the complex form of Balakrishnan's formula
`CFC.cfc_cpow_eq_integral_cpow_neg_smul_mul_ringInverse`.
The semigroup law `CFC.cfc_cpow_add` composes these powers with the integer powers of `b`.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
-/

public section

open MeasureTheory Set Metric Complex
open scoped Real

namespace CFC

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] {b : B} {z : ℂ}

/-- **Seeley's contour integral for the complex powers.** For a nonnegative element `b`,
`0 < Re z < 1` and `r ≥ 0` such that `1 - w b` is invertible for `|w| ≤ r`, the complex power
`b ^ z = cfc (· ^ z) b`, with the principal branch, is

`(sin (π z) / π) ∫_r^∞ t ^ (-z) b (1 + t b)⁻¹ dt - (i / 2π) ∮_{|w| = r} w ^ (-z) b (1 - w b)⁻¹ dw`.

As for `CFC.rpow_eq_integral_Ioi_sub_circleIntegral`, with `A = b⁻¹` the right side is
`(i / 2π) ∫_Γ λ ^ (-z) (A - λ)⁻¹ dλ` over the contour `Γ` around the spectrum of `A`. For `r = 0`
it is `CFC.cfc_cpow_eq_integral_cpow_neg_smul_mul_ringInverse`; higher powers follow from the
semigroup law `CFC.cfc_cpow_add`. -/
theorem cfc_cpow_eq_integral_Ioi_sub_circleIntegral (hb : 0 ≤ b) (hz : 0 < z.re)
    (hz1 : z.re < 1) {r : ℝ} (hr : 0 ≤ r) (hrb : ∀ w ∈ closedBall (0 : ℂ) r, IsUnit (1 - w • b)) :
    cfc (fun x : ℂ ↦ x ^ z) b =
      (sin (π * z) / π) • (∫ t in Ioi r, (t : ℂ) ^ (-z) • (b * Ring.inverse (1 + t • b))) -
        (I / (2 * π)) • ∮ w in C(0, r), w ^ (-z) • (b * Ring.inverse (1 - w • b)) := by
  rw [cfc_cpow_eq_integral_cpow_neg_smul_mul_ringInverse hb hz hz1,
    TauCeti.smul_integral_Ioi_eq_smul_integral_Ioi_sub_circleIntegral hz1 hr hrb
      (integrableOn_cpow_neg_smul_mul_ringInverse hb hz hz1)]

end CFC
