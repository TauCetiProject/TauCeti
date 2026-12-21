/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Algebra.Algebra.Spectrum
import TauCeti.Analysis.Complex.Annulus.Cut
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
formula `CFC.rpow_eq_integral_cfc_div_one_add_mul`, and the contour form is its deformation: the
part of Balakrishnan's integral over `(0, r]` is the circle integral, because the circle integral
of `λ ^ (-σ) b (1 - λ b)⁻¹` over `|λ| = r` collapses onto the cut
(`TauCeti.Complex.circleIntegral_cpow_smul_eq_smul_intervalIntegral`).

In a C⋆-algebra the same holds for the complex powers `b ^ z = cfc (· ^ z) b` with `0 < Re z < 1`,
which are Seeley's complex powers `A ^ (-z)`: `b ^ z` is

`(sin (π z) / π) ∫_r^∞ t ^ (-z) b (1 + t b)⁻¹ dt - (i / 2π) ∮_{|λ| = r} λ ^ (-z) b (1 - λ b)⁻¹ dλ`

(`CFC.cfc_cpow_eq_integral_Ioi_sub_circleIntegral`), the deformation of the complex form of
Balakrishnan's formula `CFC.cfc_cpow_eq_integral_cpow_neg_smul_mul_ringInverse`. The semigroup law
`CFC.cfc_cpow_add` composes these powers with the integer powers of `b`.

The contour form is the one in which a parametrix of `A - λ` along `Γ`, a symbol depending on the
spectral parameter, describes the powers of an elliptic operator as pseudodifferential operators.
`LinearPMap.cfc_cpow_greenOperator_eq_integral_Ioi_add_circleIntegral_resolvent` and
`LinearPMap.negPow_eq_integral_Ioi_add_circleIntegral_resolvent` state it for the negative powers
of a strictly positive unbounded operator.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, Chapter II, §10.
-/
public section

open MeasureTheory Set Metric Complex
open scoped Real

namespace CFC

section General

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {b : A}

/-- **Deformation of the cut onto the contour.** If `1 - w b` is invertible for `|w| ≤ r` and
`t ↦ t ^ (-z) b (1 + t b)⁻¹` is integrable on `(0, ∞)`, with `Re z < 1`, then Balakrishnan's
integral over `(0, ∞)` is the contour integral: its part over `(0, r]` is the integral over the
circle `|w| = r`, by `TauCeti.Complex.circleIntegral_cpow_smul_eq_smul_intervalIntegral`. -/
private theorem smul_integral_Ioi_eq_smul_integral_Ioi_sub_circleIntegral {z : ℂ}
    (hz1 : z.re < 1) {r : ℝ} (hr : 0 ≤ r) (hrb : ∀ w ∈ closedBall (0 : ℂ) r, IsUnit (1 - w • b))
    (hint : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-z) • (b * Ring.inverse (1 + t • b))) (Ioi 0)) :
    (sin (π * z) / π) • ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-z) • (b * Ring.inverse (1 + t • b)) =
      (sin (π * z) / π) • (∫ t in Ioi r, (t : ℂ) ^ (-z) • (b * Ring.inverse (1 + t • b))) -
        (I / (2 * π)) • ∮ w in C(0, r), w ^ (-z) • (b * Ring.inverse (1 - w • b)) := by
  have hFd : DifferentiableOn ℂ (fun w : ℂ ↦ b * Ring.inverse (1 - w • b)) (closedBall 0 r) :=
    ((differentiableOn_const _).sub (differentiableOn_id.smul_const b)).inverse hrb |>.const_mul b
  have hcirc := TauCeti.Complex.circleIntegral_cpow_smul_eq_smul_intervalIntegral hr
    hFd.continuousOn (hFd.mono (sdiff_subset.trans ball_subset_closedBall))
    (s := -z) (by simpa using hz1)
  -- On the cut, `1 - (-t) b` is `1 + t b`.
  simp only [neg_smul, sub_neg_eq_add, Complex.coe_smul] at hcirc
  -- The jump `-2 i sin (-π z)` across the cut, times `-i / 2π`, is `sin (π z) / π`.
  have hcoef : -(I / (2 * π)) * (-2 * I * sin (π * -z)) = sin (π * z) / π := by
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [mul_neg, sin_neg]
    field_simp
    linear_combination -sin (π * z) * I_sq
  rw [← intervalIntegral.integral_interval_add_Ioi hint (hint.mono_set (Ioi_subset_Ioi hr)),
    hcirc, ← hcoef]
  module

end General

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [PartialOrder A]
  [StarRing A] [StarOrderedRing A] [NonnegSpectrumClass ℝ A]
  [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] {b : A} {σ : ℝ}

/-- **Seeley's contour integral for the real powers.** For a nonnegative element `b`,
`0 < σ < 1` and `r ≥ 0` such that `1 - z b` is invertible for `|z| ≤ r`, `b ^ σ` is

`(sin (π σ) / π) ∫_r^∞ t ^ (-σ) b (1 + t b)⁻¹ dt - (i / 2π) ∮_{|z| = r} z ^ (-σ) b (1 - z b)⁻¹ dz`.

With `A = b⁻¹`, the integrands are the resolvents `(A + t)⁻¹ = b (1 + t b)⁻¹` and
`(A - z)⁻¹ = b (1 - z b)⁻¹`, and the right side is `(i / 2π) ∫_Γ λ ^ (-σ) (A - λ)⁻¹ dλ` over the
contour `Γ` that runs in along the upper edge of `(-∞, -r]`, clockwise around `|λ| = r` and out
along the lower edge. For `r = 0` it is `CFC.rpow_eq_integral_cfc_div_one_add_mul`. The bound
`σ < 1` is the strip in which the contour can be collapsed onto the cut; the higher powers follow
from `b ^ (k + σ) = b ^ k b ^ σ`. For complex exponents in a C⋆-algebra this is
`CFC.cfc_cpow_eq_integral_Ioi_sub_circleIntegral`. -/
theorem rpow_eq_integral_Ioi_sub_circleIntegral (hb : 0 ≤ b) (hσ : 0 < σ) (hσ1 : σ < 1) {r : ℝ}
    (hr : 0 ≤ r) (hrb : ∀ z ∈ closedBall (0 : ℂ) r, IsUnit (1 - z • b)) :
    b ^ σ = (Real.sin (π * σ) / π) • (∫ t in Ioi r, t ^ (-σ) • (b * Ring.inverse (1 + t • b))) -
      (I / (2 * π)) • ∮ z in C(0, r), z ^ (-(σ : ℂ)) • (b * Ring.inverse (1 - z • b)) := by
  -- Balakrishnan's formula, with the integrand written as `t ^ (-σ) b (1 + t b)⁻¹`.
  have hcfc (t : ℝ) (ht : t ∈ Ioi 0) :
      t ^ (-σ) • cfc (fun x : ℝ ↦ x / (1 + t * x)) b =
        t ^ (-σ) • (b * Ring.inverse (1 + t • b)) := by
    rw [TauCeti.cfc_div_one_add_mul (spectrum.isUnit_one_add_smul_of_nonneg hb (le_of_lt ht))
      (IsSelfAdjoint.of_nonneg hb)]
  -- For `t > 0` the real power `t ^ (-σ)` is the complex power `(t : ℂ) ^ (-σ)`.
  have hreal {s : Set ℝ} (hs : s ⊆ Ioi 0) :
      EqOn (fun t : ℝ ↦ t ^ (-σ) • (b * Ring.inverse (1 + t • b)))
        (fun t : ℝ ↦ (t : ℂ) ^ (-(σ : ℂ)) • (b * Ring.inverse (1 + t • b))) s := fun t ht ↦ by
    dsimp only
    rw [← ofReal_neg, ← ofReal_cpow (le_of_lt (hs ht)), Complex.coe_smul]
  have hint := ((integrableOn_rpow_neg_smul_cfc_div_one_add_mul hb hσ hσ1).congr_fun hcfc
    measurableSet_Ioi).congr_fun (hreal subset_rfl) measurableSet_Ioi
  have hsin : ((Real.sin (π * σ) / π : ℝ) : ℂ) = sin (π * σ) / π := by norm_cast
  rw [rpow_eq_integral_cfc_div_one_add_mul hb hσ hσ1, setIntegral_congr_fun measurableSet_Ioi hcfc,
    setIntegral_congr_fun measurableSet_Ioi (hreal subset_rfl),
    setIntegral_congr_fun measurableSet_Ioi (hreal (Ioi_subset_Ioi hr)), ← Complex.coe_smul,
    ← Complex.coe_smul, hsin, smul_integral_Ioi_eq_smul_integral_Ioi_sub_circleIntegral
    (by simpa using hσ1) hr hrb hint]

section Complex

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
    smul_integral_Ioi_eq_smul_integral_Ioi_sub_circleIntegral hz1 hr hrb
      (integrableOn_cpow_neg_smul_mul_ringInverse hb hz hz1)]

end Complex

end CFC
