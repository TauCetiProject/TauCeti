/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.SpecialFunctions.Integrals.PosLog
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.HaarToSphere.Complex

/-!
# The logarithmic kernel is subharmonic

In the plane `ℂ`, the logarithmic kernel `z ↦ log ‖z - a‖`, extended by `-∞` at its pole `a`, is
the basic example of an upper semicontinuous subharmonic function with values in `[-∞, ∞)`: off the
pole, `-(2π)⁻¹` times it is the planar Newtonian kernel translated to `a`,
`z ↦ TauCeti.planarNewtonianKernel (z - a)`, the fundamental solution of `-Δ` with pole `a`. It is
written here as `z ↦ ENNReal.log ‖z - a‖ₑ`, which is continuous into `EReal`, equal to
`log ‖z - a‖` off the pole and to `⊥` at the pole.

Its integral over the circle of radius `r > 0` about `x`, against the surface measure
`volume.toSphere` with which `TauCeti.ESubharmonicOn` is defined, is
`2π log (max r ‖x - a‖)` (`TauCeti.erealIntegral_toSphere_log_enorm_sub`). The surface measure of
the unit circle is arc length (`TauCeti.lintegral_toSphere_eq_lintegral_circleMap`), the pole is
a null set of the circle, and the average of `log ‖· - a‖` over a circle is Jensen's formula
`TauCeti.circleAverage_log_norm_sub_const_eq_log_max`. Since `log ‖x - a‖ ≤ log (max r ‖x - a‖)`,
the kernel is subharmonic on every subset of `ℂ` (`TauCeti.eSubharmonicOn_log_enorm_sub`).

The kernel shows what the general statements about subharmonic functions allow. Its circle means
about the pole are `log r`: they are nondecreasing in the radius and tend to the value `-∞` at the
pole (`TauCeti.tendsto_erealIntegral_toSphere_log_enorm_sub`). Its integral over every compact set
is nevertheless finite, the Lebesgue integral of `log ‖z - a‖`, although the kernel takes the value
`-∞`; this holds in every finite dimension (`TauCeti.erealIntegral_restrict_log_enorm_sub`, in
`TauCeti.MeasureTheory.Integral.EReal.Log.Basic`).

## Main declarations

* `TauCeti.erealIntegral_toSphere_log_enorm_sub`: the integral of the kernel over the circle of
  radius `r` about `x` is `2π log (max r ‖x - a‖)`.
* `TauCeti.eSubharmonicOn_log_enorm_sub`: the kernel is subharmonic on every set.
* `TauCeti.monotoneOn_erealIntegral_toSphere_log_enorm_sub`: its circle integrals about any centre
  are nondecreasing in the radius.
* `TauCeti.tendsto_erealIntegral_toSphere_log_enorm_sub`: they tend to `2π` times the value at the
  centre as the radius tends to `0`, also when the centre is the pole.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4.
-/

public section

open MeasureTheory Metric Set Filter Topology Real

namespace TauCeti

/-- At the pole, the extended logarithm of the distance is `⊥`. -/
private theorem log_enorm_sub_self (a : ℂ) : ENNReal.log ‖a - a‖ₑ = ⊥ := by
  rw [sub_self, eNorm_zero, ENNReal.log_zero]

/-- **The circle integrals of the logarithmic kernel.** The integral of `z ↦ log ‖z - a‖`, with
the value `-∞` at `a`, over the circle of radius `r > 0` about `x`, against the surface measure
`volume.toSphere`, is `2π log (max r ‖x - a‖)`. In particular its mean over a circle about the
pole is `log r`. -/
theorem erealIntegral_toSphere_log_enorm_sub (a x : ℂ) {r : ℝ} (hr : 0 < r) :
    erealIntegral (volume : Measure ℂ).toSphere
        (fun θ ↦ ENNReal.log ‖x + r • (θ : ℂ) - a‖ₑ) =
      ((2 * π * Real.log (max r ‖x - a‖) : ℝ) : EReal) := by
  -- At most one point of the circle is the pole, and points of the circle are null.
  have hnull : (volume : Measure ℂ).toSphere {θ | x + r • (θ : ℂ) = a} = 0 := by
    have hsub : {θ : sphere (0 : ℂ) 1 | x + r • (θ : ℂ) = a}.Subsingleton :=
      fun θ₁ h₁ θ₂ h₂ ↦ Subtype.ext <| smul_right_injective ℂ hr.ne' <|
        add_left_cancel (h₁.trans h₂.symm)
    rcases hsub.eq_empty_or_singleton with h | ⟨θ, h⟩
    · rw [h, measure_empty]
    · rw [h]
      exact Measure.toSphere_singleton _ (by rw [Complex.finrank_real_complex]; norm_num) θ
  have hae : (fun θ : sphere (0 : ℂ) 1 ↦ ENNReal.log ‖x + r • (θ : ℂ) - a‖ₑ) =ᵐ[_]
      fun θ ↦ ((Real.log ‖x + r • (θ : ℂ) - a‖ : ℝ) : EReal) :=
    measure_eq_zero_iff_ae_notMem.1 hnull |>.mono fun θ hθ ↦
      ENNReal.log_enorm_of_ne_zero (sub_ne_zero.2 (notMem_ofPred_iff.1 hθ))
  have hcircle (θ : ℝ) : x + r • circleMap 0 1 θ = circleMap x r θ := by
    rw [circleMap_zero, circleMap, Complex.ofReal_one, one_mul, Complex.real_smul]
  have hint : IntegrableOn (fun θ ↦ Real.log ‖circleMap x r θ - a‖) (Ioc 0 (2 * π)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).1
      ((circleIntegrable_def (Real.log ‖· - a‖) x r).1 (by fun_prop))
  rw [erealIntegral_congr_ae hae,
    erealIntegral_toSphere_eq_erealIntegral_circleMap (f := fun z ↦
      ((Real.log ‖x + r • z - a‖ : ℝ) : EReal))]
  simp_rw [hcircle]
  have havg : circleAverage (Real.log ‖· - a‖) x r = Real.log (max r ‖x - a‖) := by
    rw [circleAverage_log_norm_sub_const_eq_log_max, abs_of_pos hr]
  rw [erealIntegral_coe hint, ← intervalIntegral.integral_of_le two_pi_pos.le, ← havg,
    circleAverage_def, smul_eq_mul, mul_inv_cancel_left₀ two_pi_pos.ne']

/-- **The logarithmic kernel is subharmonic.** The function `z ↦ log ‖z - a‖`, with the value
`-∞` at its pole `a`, is upper semicontinuous subharmonic on every subset of `ℂ`. -/
theorem eSubharmonicOn_log_enorm_sub (a : ℂ) (U : Set ℂ) :
    ESubharmonicOn (fun z ↦ ENNReal.log ‖z - a‖ₑ) U := by
  refine ⟨(ENNReal.continuous_log.comp (continuous_eNorm.comp
    (continuous_sub_right a))).upperSemicontinuous.upperSemicontinuousOn U, fun z _ ↦ by simp,
    fun x r hr _ ↦ ?_⟩
  rw [erealIntegral_toSphere_log_enorm_sub a x hr, toSphere_real_univ_eq_two_mul_pi]
  rcases eq_or_ne x a with rfl | hx
  · rw [log_enorm_sub_self, EReal.coe_mul_bot_of_pos two_pi_pos]
    exact bot_le
  · rw [ENNReal.log_enorm_of_ne_zero (sub_ne_zero.2 hx), ← EReal.coe_mul, EReal.coe_le_coe_iff]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (norm_pos_iff.2 (sub_ne_zero.2 hx)) (le_max_right _ _)) two_pi_pos.le

/-- The circle integrals of the logarithmic kernel about any centre are nondecreasing in the
radius. -/
theorem monotoneOn_erealIntegral_toSphere_log_enorm_sub (a x : ℂ) :
    MonotoneOn (fun r : ℝ ↦ erealIntegral (volume : Measure ℂ).toSphere
      (fun θ ↦ ENNReal.log ‖x + r • (θ : ℂ) - a‖ₑ)) (Ioi 0) := by
  intro r hr s hs hrs
  simp only [erealIntegral_toSphere_log_enorm_sub a x hr,
    erealIntegral_toSphere_log_enorm_sub a x hs, EReal.coe_le_coe_iff]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (lt_max_of_lt_left hr)
    (max_le_max_right _ hrs)) two_pi_pos.le

/-- **The circle means of the logarithmic kernel tend to its value.** As the radius tends to `0`,
the integrals of the kernel over the circles about `x` tend to `2π` times its value at `x`. At the
pole `x = a` the integrals are `2π log r`, and they tend to `-∞`. -/
theorem tendsto_erealIntegral_toSphere_log_enorm_sub (a x : ℂ) :
    Tendsto (fun r : ℝ ↦ erealIntegral (volume : Measure ℂ).toSphere
      (fun θ ↦ ENNReal.log ‖x + r • (θ : ℂ) - a‖ₑ)) (𝓝[>] 0)
      (𝓝 ((2 * π : ℝ) * ENNReal.log ‖x - a‖ₑ)) := by
  have hint : ∀ᶠ r : ℝ in 𝓝[>] 0, erealIntegral (volume : Measure ℂ).toSphere
      (fun θ ↦ ENNReal.log ‖x + r • (θ : ℂ) - a‖ₑ) =
        ((2 * π * Real.log (max r ‖x - a‖) : ℝ) : EReal) :=
    eventually_mem_nhdsWithin.mono fun r hr ↦ erealIntegral_toSphere_log_enorm_sub a x hr
  refine Tendsto.congr' (EventuallyEq.symm hint) ?_
  rcases eq_or_ne x a with rfl | hx
  · -- At the pole the integrals are `2π log r`, which tend to `-∞`.
    rw [log_enorm_sub_self, EReal.coe_mul_bot_of_pos two_pi_pos]
    have hlog : Tendsto (fun r : ℝ ↦ 2 * π * Real.log (max r ‖x - x‖)) (𝓝[>] 0) atBot := by
      simp only [sub_self, norm_zero]
      refine (Real.tendsto_log_nhdsGT_zero.const_mul_atBot two_pi_pos).congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with r hr
      rw [max_eq_left (le_of_lt hr)]
    exact EReal.tendsto_coe_atBot.comp hlog
  · -- Off the pole the integrals are eventually constant, equal to `2π log ‖x - a‖`.
    have hpos : 0 < ‖x - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
    rw [ENNReal.log_enorm_of_ne_zero (sub_ne_zero.2 hx), ← EReal.coe_mul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hpos] with r hr
    rw [max_eq_right hr.2.le]

end TauCeti
