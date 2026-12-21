/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import TauCeti.Algebra.Algebra.Spectrum
import TauCeti.Analysis.Complex.Annulus.SeeleyContour
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Resolvent

/-!
# Seeley's contour integral for the powers between `0` and `1`

Let `b` be a nonnegative element of a complex Banach algebra with a real continuous functional
calculus, such as a positive operator on a Hilbert space, and think of `b` as the inverse of a
positive operator `A = b⁻¹`. For `λ` with `1 - λ b` invertible, the resolvent of `A` is
`(A - λ)⁻¹ = b (1 - λ b)⁻¹`. Seeley's formula writes the negative powers of `A`, that is the
positive powers of `b`, as a contour integral of this resolvent:

`b ^ σ = (i / 2π) ∫_Γ λ ^ (-σ) b (1 - λ b)⁻¹ dλ`

for `0 < σ < 1`, with the principal branch of `λ ^ (-σ)`. The contour `Γ` comes in from `-∞` along
the upper edge of the negative real axis, goes clockwise around the circle `|λ| = r`, and returns
to `-∞` along the lower edge. It encloses the spectrum of `A` as soon as `1 - λ b` is invertible
for `|λ| ≤ r`, for instance when `r ‖b‖ < 1`. Its two edges contribute
`(sin (π σ) / π) ∫_r^∞ t ^ (-σ) b (1 + t b)⁻¹ dt`, and the circle contributes
`-(i / 2π) ∮_{|λ| = r} λ ^ (-σ) b (1 - λ b)⁻¹ dλ`, written with Mathlib's counterclockwise circle
integral. So for every such `r ≥ 0`, `b ^ σ` is

`(sin (π σ) / π) ∫_r^∞ t ^ (-σ) b (1 + t b)⁻¹ dt - (i / 2π) ∮_{|λ| = r} λ ^ (-σ) b (1 - λ b)⁻¹ dλ`

(`CFC.rpow_eq_integral_Ioi_sub_circleIntegral`). For `r = 0` this is Balakrishnan's real-axis
formula `CFC.rpow_eq_integral_cfc_div_one_add_mul`, and the contour form is its deformation.

The deformation needs no functional calculus and holds for complex exponents in every complex
Banach algebra (`TauCeti.smul_integral_Ioi_zero_eq_smul_integral_Ioi_sub_circleIntegral`); the
theorem here applies it at the real exponent `σ`. The complex powers of a nonnegative element of a
C⋆-algebra satisfy the same formula, `TauCeti.cfc_cpow_eq_integral_Ioi_sub_circleIntegral`.

The contour form is the one in which a parametrix of `A - λ` along `Γ`, a symbol depending on the
spectral parameter, describes the powers of an elliptic operator as pseudodifferential operators.
`LinearPMap.negCpow_eq_integral_Ioi_add_circleIntegral_resolvent` and
`LinearPMap.negPow_eq_integral_Ioi_add_circleIntegral_resolvent` state it for the complex and the
real negative powers of a strictly positive unbounded operator.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, Chapter II, §10.
-/

public section

open MeasureTheory Set Metric Complex Filter Topology
open scoped Real ENNReal NNReal

namespace CFC

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [PartialOrder A]
  [StarRing A] [StarOrderedRing A] [NonnegSpectrumClass ℝ A]
  [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] {b : A} {σ : ℝ}

/-- Balakrishnan's formula `CFC.rpow_eq_integral_cfc_div_one_add_mul` with the integrand written
as `t ^ (-σ) b (1 + t b)⁻¹`, together with the integrability of that integrand on `(0, ∞)`. -/
private theorem integrableOn_and_rpow_eq_integral_mul_ringInverse (hb : 0 ≤ b) (hσ : 0 < σ)
    (hσ1 : σ < 1) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-σ) • (b * Ring.inverse (1 + t • b))) (Ioi 0) ∧
      b ^ σ = (Real.sin (π * σ) / π) •
        ∫ t in Ioi (0 : ℝ), t ^ (-σ) • (b * Ring.inverse (1 + t • b)) := by
  have hcfc (t : ℝ) (ht : t ∈ Ioi 0) :
      t ^ (-σ) • cfc (fun x : ℝ ↦ x / (1 + t * x)) b =
        t ^ (-σ) • (b * Ring.inverse (1 + t • b)) := by
    rw [TauCeti.cfc_div_one_add_mul
      (spectrum.isUnit_one_add_smul_of_nonneg hb (le_of_lt ht)) (IsSelfAdjoint.of_nonneg hb)]
  refine ⟨(integrableOn_rpow_neg_smul_cfc_div_one_add_mul hb hσ hσ1).congr_fun hcfc
    measurableSet_Ioi, ?_⟩
  rw [rpow_eq_integral_cfc_div_one_add_mul hb hσ hσ1, setIntegral_congr_fun measurableSet_Ioi hcfc]

/-- **Seeley's contour integral for the real powers.** For a nonnegative element `b`,
`0 < σ < 1` and `r ≥ 0` such that `1 - z b` is invertible for `|z| ≤ r`, `b ^ σ` is

`(sin (π σ) / π) ∫_r^∞ t ^ (-σ) b (1 + t b)⁻¹ dt - (i / 2π) ∮_{|z| = r} z ^ (-σ) b (1 - z b)⁻¹ dz`.

With `A = b⁻¹`, the integrands are the resolvents `(A + t)⁻¹ = b (1 + t b)⁻¹` and
`(A - z)⁻¹ = b (1 - z b)⁻¹`, and the right side is `(i / 2π) ∫_Γ λ ^ (-σ) (A - λ)⁻¹ dλ` over the
contour `Γ` that runs in along the upper edge of `(-∞, -r]`, clockwise around `|λ| = r` and out
along the lower edge. For `r = 0` it is `CFC.rpow_eq_integral_cfc_div_one_add_mul`. The bound
`σ < 1` is the strip in which the contour can be collapsed onto the cut; the higher powers follow
from `b ^ (k + σ) = b ^ k b ^ σ`. -/
theorem rpow_eq_integral_Ioi_sub_circleIntegral (hb : 0 ≤ b) (hσ : 0 < σ) (hσ1 : σ < 1) {r : ℝ}
    (hr : 0 ≤ r) (hrb : ∀ z ∈ closedBall (0 : ℂ) r, IsUnit (1 - z • b)) :
    b ^ σ = (Real.sin (π * σ) / π) • (∫ t in Ioi r, t ^ (-σ) • (b * Ring.inverse (1 + t • b))) -
      (I / (2 * π)) • ∮ z in C(0, r), z ^ (-(σ : ℂ)) • (b * Ring.inverse (1 - z • b)) := by
  obtain ⟨hint, hbal⟩ := integrableOn_and_rpow_eq_integral_mul_ringInverse hb hσ hσ1
  -- On `(0, ∞)` the real integrand is the complex one at the exponent `σ`.
  have hF {r : ℝ} (hr : 0 ≤ r) : EqOn (fun t : ℝ ↦ t ^ (-σ) • (b * Ring.inverse (1 + t • b)))
      (fun t : ℝ ↦ (t : ℂ) ^ (-(σ : ℂ)) • (b * Ring.inverse (1 + (t : ℂ) • b))) (Ioi r) :=
    fun t (ht : r < t) ↦ by
      dsimp only
      rw [← ofReal_neg, ← ofReal_cpow (hr.trans ht.le), Complex.coe_smul, Complex.coe_smul]
  have hsin (Y : A) : (Real.sin (π * σ) / π) • Y = (sin (π * σ) / π) • Y := by
    rw [← Complex.coe_smul, ofReal_div, ofReal_sin, ofReal_mul]
  rw [hbal, hsin, hsin, setIntegral_congr_fun measurableSet_Ioi (hF le_rfl),
    setIntegral_congr_fun measurableSet_Ioi (hF hr)]
  exact TauCeti.smul_integral_Ioi_zero_eq_smul_integral_Ioi_sub_circleIntegral
    (by simpa using hσ1) hr hrb (hint.congr_fun (hF le_rfl) measurableSet_Ioi)

end CFC
