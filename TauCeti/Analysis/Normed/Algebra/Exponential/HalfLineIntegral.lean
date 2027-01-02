/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Algebra.Ring.Invertible
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# The integral of the exponential over the half-line and the resolvent

Let `b` be an element of a real Banach algebra for which `t ↦ exp (t b)` is integrable on
`(0, ∞)`. Then `b` is invertible and `b⁻¹ = -∫₀^∞ exp (t b) dt`. An exponential bound
`‖exp (t b)‖ ≤ C e^{-γ t}` for `t > 0`, with `γ > 0`, gives the integrability and the estimate
`‖b⁻¹‖ ≤ C / γ`.

For an element `a` of a Banach algebra over `𝕜 = ℝ` or `ℂ` with `‖exp (t a)‖ ≤ C e^{ω t}` for
`t > 0`, applying this to `b = a - z1` shows that every `z` with `re z > ω` lies in the resolvent
set, and that `‖(z1 - a)⁻¹‖ ≤ C / (re z - ω)`.

## Main results

* `NormedSpace.mul_integral_Ioi_exp_smul`, `NormedSpace.integral_Ioi_exp_smul_mul`: if
  `t ↦ exp (t b)` is integrable on `(0, ∞)`, its integral is a two-sided inverse of `-b`.
* `NormedSpace.isUnit_of_integrableOn_exp_smul`,
  `NormedSpace.ringInverse_eq_neg_integral_Ioi_exp_smul`:
  such a `b` is invertible, with inverse `-∫₀^∞ exp (t b) dt`.
* `NormedSpace.integrableOn_Ioi_exp_smul`, `NormedSpace.norm_ringInverse_le_of_norm_exp_smul_le`:
  integrability and the bound `‖b⁻¹‖ ≤ C / γ` under exponential decay.
* `spectrum.mem_resolventSet_of_norm_exp_smul_le`, `spectrum.norm_resolvent_le_of_norm_exp_smul_le`:
  the resolvent set and the resolvent bound to the right of the growth exponent.

## References

* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Springer, 2000, Section I.3 and Theorem II.1.10.
-/

public section

open Filter MeasureTheory Set Topology

namespace NormedSpace

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B] {b : B}

/-- If `t ↦ exp (t b)` is integrable on `(0, ∞)`, then `b ∫₀^∞ exp (t b) dt = -1`. -/
theorem mul_integral_Ioi_exp_smul (hb : IntegrableOn (fun t : ℝ ↦ exp (t • b)) (Ioi 0)) :
    b * ∫ t in Ioi (0 : ℝ), exp (t • b) = -1 := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ exp (t • b)) (b * exp (t • b)) t :=
    hasDerivAt_exp_smul_const' b t
  have hi : IntegrableOn (fun t : ℝ ↦ b * exp (t • b)) (Ioi 0) := hb.const_mul b
  have h := integral_Ioi_of_hasDerivAt_of_integrableOn (hd 0).continuousAt.continuousWithinAt
    (fun t _ ↦ hd t) hi hb
  rwa [zero_smul, exp_zero, integral_const_mul_of_integrable hb] at h

/-- If `t ↦ exp (t b)` is integrable on `(0, ∞)`, then `(∫₀^∞ exp (t b) dt) b = -1`. -/
theorem integral_Ioi_exp_smul_mul (hb : IntegrableOn (fun t : ℝ ↦ exp (t • b)) (Ioi 0)) :
    (∫ t in Ioi (0 : ℝ), exp (t • b)) * b = -1 := by
  have hcomm (t : ℝ) : exp (t • b) * b = b * exp (t • b) :=
    (((Commute.refl b).smul_left t).exp_left).eq
  rw [← integral_mul_const_of_integrable hb]
  simp_rw [hcomm]
  rw [integral_const_mul_of_integrable hb, mul_integral_Ioi_exp_smul hb]

/-- If `t ↦ exp (t b)` is integrable on `(0, ∞)`, then `b` is invertible. -/
theorem isUnit_of_integrableOn_exp_smul
    (hb : IntegrableOn (fun t : ℝ ↦ exp (t • b)) (Ioi 0)) : IsUnit b :=
  ⟨⟨b, -∫ t in Ioi (0 : ℝ), exp (t • b), by rw [mul_neg, mul_integral_Ioi_exp_smul hb, neg_neg],
    by rw [neg_mul, integral_Ioi_exp_smul_mul hb, neg_neg]⟩, rfl⟩

/-- If `t ↦ exp (t b)` is integrable on `(0, ∞)`, then `b⁻¹ = -∫₀^∞ exp (t b) dt`. -/
theorem ringInverse_eq_neg_integral_Ioi_exp_smul
    (hb : IntegrableOn (fun t : ℝ ↦ exp (t • b)) (Ioi 0)) :
    Ring.inverse b = -∫ t in Ioi (0 : ℝ), exp (t • b) := by
  refine (isUnit_of_integrableOn_exp_smul hb).mul_left_cancel ?_
  rw [Ring.mul_inverse_cancel b (isUnit_of_integrableOn_exp_smul hb), mul_neg,
    mul_integral_Ioi_exp_smul hb, neg_neg]

variable {C γ : ℝ}

/-- If `‖exp (t b)‖ ≤ C e^{-γ t}` for `t > 0`, with `γ > 0`, then `t ↦ exp (t b)` is integrable
on `(0, ∞)`. -/
theorem integrableOn_Ioi_exp_smul (hγ : 0 < γ)
    (hb : ∀ t : ℝ, 0 < t → ‖exp (t • b)‖ ≤ C * Real.exp (-γ * t)) :
    IntegrableOn (fun t : ℝ ↦ exp (t • b)) (Ioi 0) := by
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℝ B
  exact TauCeti.integrableOn_Ioi_of_norm_le_mul_exp_neg_mul (C := C) hγ
    (Continuous.aestronglyMeasurable (by fun_prop)) (by simpa only [mem_Ioi, neg_mul] using hb)

/-- **The inverse of an exponentially stable element.** If `‖exp (t b)‖ ≤ C e^{-γ t}` for `t > 0`,
with `γ > 0`, then `‖b⁻¹‖ ≤ C / γ`. -/
theorem norm_ringInverse_le_of_norm_exp_smul_le (hγ : 0 < γ)
    (hb : ∀ t : ℝ, 0 < t → ‖exp (t • b)‖ ≤ C * Real.exp (-γ * t)) :
    ‖Ring.inverse b‖ ≤ C / γ := by
  rw [ringInverse_eq_neg_integral_Ioi_exp_smul (integrableOn_Ioi_exp_smul hγ hb), norm_neg]
  simpa using TauCeti.norm_integral_Ioi_le_of_norm_le_mul_exp (x := 0) (C := C)
    (f := fun t : ℝ ↦ exp (t • b)) hγ
    (ae_restrict_of_forall_mem measurableSet_Ioi (by simpa only [mem_Ioi, neg_mul] using hb))

end NormedSpace

namespace spectrum

open NormedSpace

variable {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
  {a : A} {C ω : ℝ} {z : 𝕜}

/-- If `‖exp (t a)‖ ≤ C e^{ω t}` for `t > 0` and `re z > ω`, then `a - z1` is invertible and its
inverse has norm at most `C / (re z - ω)`. -/
private theorem isUnit_sub_algebraMap_and_norm_ringInverse_le
    (ha : ∀ t : ℝ, 0 < t → ‖exp ((t : 𝕜) • a)‖ ≤ C * Real.exp (ω * t)) (hz : ω < RCLike.re z) :
    IsUnit (a - algebraMap 𝕜 A z) ∧
      ‖Ring.inverse (a - algebraMap 𝕜 A z)‖ ≤ C / (RCLike.re z - ω) := by
  let _ : NormedAlgebra ℝ A := .restrictScalars ℝ 𝕜 A
  have _ : IsScalarTower ℝ 𝕜 A := .restrictScalars ℝ 𝕜 A
  -- Splitting off the scalar, `exp (t (a - z1)) = e^{-tz} exp (t a)` decays with rate `re z - ω`.
  have hb (t : ℝ) (ht : 0 < t) :
      ‖exp (t • (a - algebraMap 𝕜 A z))‖ ≤ C * Real.exp (-(RCLike.re z - ω) * t) := by
    have h : t • (a - algebraMap 𝕜 A z) = (t : 𝕜) • a + algebraMap 𝕜 A (-(t * z)) := by
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_sub,
        Algebra.smul_def (t : 𝕜) (algebraMap 𝕜 A z), map_neg, map_mul, sub_eq_add_neg]
    rw [h, TauCeti.norm_exp_add_algebraMap, map_neg, RCLike.re_ofReal_mul]
    calc Real.exp (-(t * RCLike.re z)) * ‖exp ((t : 𝕜) • a)‖
        ≤ Real.exp (-(t * RCLike.re z)) * (C * Real.exp (ω * t)) := by gcongr; exact ha t ht
      _ = C * Real.exp (-(RCLike.re z - ω) * t) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring
  exact ⟨isUnit_of_integrableOn_exp_smul (integrableOn_Ioi_exp_smul (sub_pos.2 hz) hb),
    norm_ringInverse_le_of_norm_exp_smul_le (sub_pos.2 hz) hb⟩

/-- If `‖exp (t a)‖ ≤ C e^{ω t}` for `t > 0`, then every `z` with `re z > ω` lies in the resolvent
set of `a`. -/
theorem mem_resolventSet_of_norm_exp_smul_le
    (ha : ∀ t : ℝ, 0 < t → ‖exp ((t : 𝕜) • a)‖ ≤ C * Real.exp (ω * t)) (hz : ω < RCLike.re z) :
    z ∈ resolventSet 𝕜 a :=
  mem_resolventSet_iff.2 (IsUnit.sub_iff.1 (isUnit_sub_algebraMap_and_norm_ringInverse_le ha hz).1)

/-- If `‖exp (t a)‖ ≤ C e^{ω t}` for `t > 0`, then `‖(z1 - a)⁻¹‖ ≤ C / (re z - ω)` for
`re z > ω`. -/
theorem norm_resolvent_le_of_norm_exp_smul_le
    (ha : ∀ t : ℝ, 0 < t → ‖exp ((t : 𝕜) • a)‖ ≤ C * Real.exp (ω * t)) (hz : ω < RCLike.re z) :
    ‖resolvent a z‖ ≤ C / (RCLike.re z - ω) := by
  rw [resolvent, ← neg_sub a, TauCeti.ringInverse_neg, norm_neg]
  exact (isUnit_sub_algebraMap_and_norm_ringInverse_le ha hz).2

end spectrum
