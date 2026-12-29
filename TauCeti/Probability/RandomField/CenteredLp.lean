/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomField.Stationary
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# A second-order field as a family of vectors in complex `L²`

A real second-order field `Z : T → Ω → ℝ` over a finite measure `P` gives the family of vectors
`t ↦ Z t - E Z t` in the complex Hilbert space `L²(P; ℂ)`. The inner products of the family are the
covariances of the field, so the Hilbert space theory of a family with prescribed inner products
applies to `Z`. The scalars are complex because the spectral theory of stationary families
integrates against the characters `t ↦ exp (2πiξt)`.

Here `E Z t` is the integral `∫ Z t dP`, not divided by the mass of `P`; it is also the constant
subtracted in Mathlib's covariance. When `P` is a probability measure it is the mean of `Z t`, and
`Z t - E Z t` has mean zero. For any other finite measure, calling `Z t - E Z t` *centred* only
names this subtraction: its integral need not be zero.

## Main definitions

* `TauCeti.IsSecondOrderField.centeredLp`: the centred field as a family in `L²(P; ℂ)`.

## Main results

* `TauCeti.IsSecondOrderField.inner_centeredLp`: `⟪Z s - E Z s, Z t - E Z t⟫ = cov(Z s, Z t)`.
* `TauCeti.IsSecondOrderStationary.isInnerStationary_centeredLp`: the family of a second-order
  stationary field on an additive group is stationary.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace TauCeti

variable {Ω T : Type*} [MeasurableSpace Ω] {Z : T → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]

namespace IsSecondOrderField

/-- The complex-valued variable `Z t - E Z t`, with `E Z t = ∫ Z t dP`, is square integrable. -/
theorem memLp_ofReal_sub_integral (hZ : IsSecondOrderField Z P) (t : T) :
    MemLp (fun ω ↦ ((Z t ω - P[Z t] : ℝ) : ℂ)) 2 P :=
  (hZ.memLp t).sub_integral.ofReal

/-- The **centred field in complex `L²`**: the family `t ↦ Z t - E Z t` of vectors in
`L²(P; ℂ)`, for a second-order field `Z` over a finite measure `P`. Here `E Z t` is the integral
`∫ Z t dP`, not divided by the mass of `P`. So `Z t - E Z t` has mean zero, as the name suggests,
when `P` is a probability measure, but not in general for other finite measures. -/
noncomputable def centeredLp (hZ : IsSecondOrderField Z P) (t : T) : Lp ℂ 2 P :=
  (hZ.memLp_ofReal_sub_integral t).toLp _

/-- Unfolds `TauCeti.IsSecondOrderField.centeredLp`. -/
theorem centeredLp_def (hZ : IsSecondOrderField Z P) (t : T) :
    hZ.centeredLp t = (hZ.memLp_ofReal_sub_integral t).toLp _ :=
  (rfl)

/-- The vector `centeredLp t` is represented by `Z t - E Z t`. -/
theorem coeFn_centeredLp (hZ : IsSecondOrderField Z P) (t : T) :
    hZ.centeredLp t =ᵐ[P] fun ω ↦ ((Z t ω - P[Z t] : ℝ) : ℂ) :=
  (hZ.memLp_ofReal_sub_integral t).coeFn_toLp

/-- The inner products of the centred field in complex `L²` are the covariances of the field. -/
@[simp]
theorem inner_centeredLp (hZ : IsSecondOrderField Z P) (s t : T) :
    ⟪hZ.centeredLp s, hZ.centeredLp t⟫_ℂ = cov[Z s, Z t; P] := by
  rw [centeredLp_def, L2.toLp_inner_of_ae_eq (hZ.memLp_ofReal_sub_integral s)
    (hZ.coeFn_centeredLp t), covariance, ← integral_complex_ofReal]
  simp only [RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]

/-- The squared norm of the centred field at `t` is the variance of `Z t`. -/
@[simp]
theorem norm_centeredLp_sq (hZ : IsSecondOrderField Z P) (t : T) :
    ‖hZ.centeredLp t‖ ^ 2 = Var[Z t; P] := by
  have h := hZ.inner_centeredLp t t
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    covariance_self (hZ.memLp t).aestronglyMeasurable.aemeasurable] at h
  exact_mod_cast h

end IsSecondOrderField

/-- The centred field of a second-order stationary field is a stationary family in complex
`L²`. -/
theorem IsSecondOrderStationary.isInnerStationary_centeredLp {G : Type*} [AddCommGroup G]
    {Z : G → Ω → ℝ} (hZ : IsSecondOrderStationary Z P) :
    IsInnerStationary ℂ hZ.isSecondOrderField.centeredLp := by
  refine isInnerStationary_iff.2 fun s t ↦ ?_
  simp only [IsSecondOrderField.inner_centeredLp, hZ.covariance_eq, zero_sub, neg_sub]

end TauCeti
